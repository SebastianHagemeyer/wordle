
import sys
import math
import time
import tkinter as tk
from tkinter import ttk, messagebox
from PIL import Image, ImageTk, ImageGrab
import queue
from config import YELLOWTARGET, GREYTARGET, GREENTARGET, NWTARGET
import threading
import interception as insep   # <- module-level API

insep.auto_capture_devices()

from PIL import ImageStat
from collections import Counter, defaultdict

import string 

# Optional OS integrations
try:
    import win32gui, win32con
    WIN32_OK = True
except Exception:
    win32gui = win32con = None
    WIN32_OK = False

try:
    import pyautogui
    PYAUTO_OK = True
except Exception:
    pyautogui = None
    PYAUTO_OK = False


class WordleSolver:
    def __init__(self, all_words: list[str], shortwords: list[str] = None):
        """
        all_words: full list of guessable words (~13k).
        We'll filter candidates down from this.
        """
        self.all_words = [w.strip().lower() for w in all_words if len(w.strip()) == 5]
        self.shortwords = [w.strip().lower() for w in shortwords if len(w.strip()) == 5]
        self.reset()

    def _topk_by_freq(self, pool, K=150, mode="explore"):
        if not pool:
            return []
        pos_freq = [Counter() for _ in range(5)]
        glob = Counter()
        for w in self.candidates:
            for i, ch in enumerate(w):
                pos_freq[i][ch] += 1
            for ch in set(w):
                glob[ch] += 1

        unknown = set(string.ascii_lowercase) - self.known_present - self.known_absent

        def cheap_score(w):
            seen, s = set(), 0
            for i, ch in enumerate(w):
                s += pos_freq[i][ch]
                seen.add(ch)
            s += sum(glob[ch] for ch in seen)
            if len(seen) < 5:
                s *= 0.9 if mode == "explore" else 0.95
            if mode == "explore":
                s += 0.5 * sum(glob[ch] for ch in (seen & unknown))
            return s

        scored = [(cheap_score(w), w) for w in pool if w not in self.tried]
        scored.sort(reverse=True)
        return [w for _, w in scored[:min(K, len(scored))]]
    
    def _feedback(self, guess: str, answer: str) -> tuple:
        k = (guess, answer)
        if k in self._pattern_cache:
            return self._pattern_cache[k]
        res = [0]*5
        a = list(answer)
        for i, g in enumerate(guess):
            if g == a[i]:
                res[i] = 2
                a[i] = None
        for i, g in enumerate(guess):
            if res[i] == 0 and g in a:
                res[i] = 1
                a[a.index(g)] = None
        t = tuple(res)
        self._pattern_cache[k] = t
        return t
    
  
    def _entropy_score(self, guess: str) -> float:
        """
        Expected information (bits) of 'guess' over current candidates.
        Higher is better. We evaluate vs *candidates* (the hypotheses).
        """
        bucket = defaultdict(int)
        for ans in self.candidates:
            bucket[self._feedback(guess, ans)] += 1
        n = len(self.candidates)
        H = 0.0
        for c in bucket.values():
            p = c / n
            H -= p * math.log2(p)
        return H
    def _discriminators_by_pos(self):
        """
        For current self.candidates, return:
        - by_pos[i]: set of letters that vary at position i (0<freq<len(cands))
        - global_set: union of by_pos + letters that appear in some but not all words
        """
        cands = self.candidates
        n = len(cands)
        by_pos = [set() for _ in range(5)]
        if n <= 1:
            return by_pos, set()

        # per-position variation
        for i in range(5):
            freq = Counter(w[i] for w in cands)
            by_pos[i] = {ch for ch, f in freq.items() if 0 < f < n}

        # global variation (letters present in some but not all)
        union = set().union(*map(set, cands))
        inter = set(cands[0])
        for w in cands[1:]:
            inter &= set(w)
        global_set = (union - inter) | set().union(*by_pos)
        return by_pos, global_set
    def _discriminators(self) -> set[str]:
        """
        Letters that distinguish current candidates (appear in some but not all).
        Also includes letters that vary by position.
        """
        if not self.candidates:
            return set()
        # letters present anywhere
        union = set().union(*map(set, self.candidates))
        inter = set(self.candidates[0])
        for w in self.candidates[1:]:
            inter &= set(w)
        varying = union - inter

        # letters that differ by position (e.g., ?=M/C/D/Z at slot 4)
        by_pos = [Counter(w[i] for w in self.candidates) for i in range(5)]
        for c in by_pos:
            varying |= set(k for k,v in c.items() if 0 < v < len(self.candidates))
        return varying
    def _pick_probe_cover(self):
        """
        Choose a non-candidate probe from all_words that covers the most
        'discriminator' letters (esp. at varying positions), with 5 unique letters.
        Never returns a candidate unless there's truly no alternative.
        """
        if not self.candidates:
            return ""

        by_pos, global_diff = self._discriminators_by_pos()
        # don't waste on known-absent letters
        global_diff -= self.known_absent

        best, best_key = "", (-1, -1.0)  # (coverage_score, entropy)
        for w in self.all_words:
            if w in self.tried:
                continue
            if w in self.candidates:
                # try to avoid burning a candidate in probe mode
                continue
            letters = set(w)

            # coverage: letters that actually discriminate the set
            cov_global = len(letters & global_diff)

            # bonus: letters placed in varying positions (don’t require same slot)
            cov_pos = 0
            for i, s in enumerate(by_pos):
                if s and w[i] in s:
                    cov_pos += 1

            # prefer 5-unique-letter probes
            uniq_pen = 0 if len(letters) == 5 else 1

            cov_score = 2*cov_pos + cov_global - 2*uniq_pen
            if cov_score < 0:
                continue

            # tie-break by entropy on candidates
            ent = self._entropy_score(w)
            key = (cov_score, ent)
            if key > best_key:
                best_key, best = key, w

        # If we found none (rare), allow a candidate with best entropy as last resort
        if not best:
            pool = [w for w in self.all_words if w not in self.tried]
            best = max(pool, key=self._entropy_score, default="")
        return best
    def reset(self):
        self.candidates = self.all_words[:]
        self.pos_must   = [None]*5
        self.pos_forbid = [set() for _ in range(5)]
        self.min_counts = Counter()
        self.max_counts = defaultdict(lambda: 5)
        self.tried = set()
        self.known_present = set()
        self.known_absent  = set()
        self.round_idx = 0
        self._pattern_cache = {}


    def _one_slot_fork(self):
        """Return (slot, choices_set) if all candidates only differ at one slot."""
        if not self.candidates:
            return None
        base = self.candidates[0]
        varying_slots = []
        for i in range(5):
            letters = {w[i] for w in self.candidates}
            if len(letters) > 1:
                varying_slots.append((i, letters))
        if len(varying_slots) == 1:
            i, letters = varying_slots[0]
            # sanity: other slots identical across all candidates
            for j in range(5):
                if j == i: 
                    continue
                if {w[j] for w in self.candidates} != {base[j]}:
                    return None
            return (i, letters)
        return None

    def _pick_fork_probe(self, slot, letters_set, max_pack=4):
        """
        Choose a non-candidate word that contains as many letters from letters_set
        as possible, but NOT in the fork slot. Place them in other slots so the
        correct one lights 'YELLOW'.
        """
        best, best_key = "", (-1, -1.0)
        for w in self.all_words:
            if w in self.tried or w in self.candidates:
                continue
            # don't put one of the fork letters in the forked slot (avoid accidental GREEN)
            if w[slot] in letters_set:
                continue
            pack = sum((ch in letters_set) for ch in set(w))
            if pack == 0:
                continue
            # prefer unique letters & pack more of the fork letters
            uniq_pen = 0 if len(set(w)) == 5 else 1
            cov_score = 3*min(pack, max_pack) - 2*uniq_pen
            if cov_score < 0:
                continue
            # tie-break by entropy vs current candidates
            ent = self._entropy_score(w)
            key = (cov_score, ent)
            if key > best_key:
                best_key, best = key, w
        return best

    # ---- call this ONLY when the game rejects a word ----
    def mark_invalid(self, w: str):
        w = w.lower()
        #self.invalid.add(w)
        # remove from pools so it will never be proposed again
        if w in self.candidates:
            self.candidates = [x for x in self.candidates if x != w]
        # optional: also drop from the master list to speed future scoring
        self.all_words = [x for x in self.all_words if x != w]

        try:
            with open("./invalid.txt", "a", encoding="utf-8") as f:
                f.write(w + "\n")
        except Exception as e:
            print("Could not write invalid.txt:", e)

    def apply_feedback(self, guess: str, colours: list[str]):
        guess = guess.lower()
        # 1. position rules
        for i, (ch, col) in enumerate(zip(guess, colours)):
            if col == "GREEN":
                self.pos_must[i] = ch
            elif col == "YELLOW":
                self.pos_forbid[i].add(ch)

        # 2. min counts from G/Y
        gy_counts = Counter(ch for ch, col in zip(guess, colours) if col in ("GREEN","YELLOW"))
        for ch, c in gy_counts.items():
            if self.min_counts[ch] < c:
                self.min_counts[ch] = c

        # 3. max caps from GREY
        seen_grey = {ch for ch, col in zip(guess, colours) if col == "GREY"}
        for ch in set(guess):
            if ch in seen_grey:
                self.max_counts[ch] = min(self.max_counts[ch], gy_counts.get(ch, 0))

        # tracking
        self.tried.add(guess)
        self.known_present |= set(gy_counts.keys())
        for ch in set(guess):
            if self.max_counts[ch] == 0:
                self.known_absent.add(ch)
        self.round_idx += 1

    def _ok(self, word: str) -> bool:
        for i, must in enumerate(self.pos_must):
            if must is not None and word[i] != must:
                return False
            if word[i] in self.pos_forbid[i]:
                return False
        wc = Counter(word)
        for ch, m in self.min_counts.items():
            if wc[ch] < m:
                return False
        for ch, M in self.max_counts.items():
            if wc[ch] > M:
                return False
        return True

    def filter_candidates(self):
        self.candidates = [w for w in self.candidates if self._ok(w)]

    def _build_freqs(self):
        pos_freq = [Counter() for _ in range(5)]
        glob = Counter()
        for w in self.candidates:
            for i, ch in enumerate(w):
                pos_freq[i][ch] += 1
            for ch in set(w):
                glob[ch] += 1
        return pos_freq, glob

    def _score_word(self, w, pos_freq, glob, mode="exploit"):
        seen, s = set(), 0
        for i, ch in enumerate(w):
            s += pos_freq[i][ch]
            seen.add(ch)
        s += sum(glob[ch] for ch in seen)
        if len(seen) < 5:
            s *= 0.9 if mode=="explore" else 0.95
        # in explore mode, reward unseen letters
        if mode=="explore":
            unknown = set(string.ascii_lowercase) - self.known_present - self.known_absent
            s += 0.5 * sum(glob[ch] for ch in (seen & unknown))
        return s

    def pick_best(self, probe_threshold_large=50, force_probe_small=True):
        n = len(self.candidates)
        if n == 0:
            return ""
        if n == 1:
            w = self.candidates[0]
            return w if w not in self.tried else next((c for c in self.candidates if c not in self.tried), w)

        # --- Rounds 1–2: restrict to shortwords (small opener list) ---
        if self.round_idx < 2 and self.shortwords:
            pool = [w for w in self.shortwords if w not in self.tried]
            if pool:
                shortlist = self._topk_by_freq(pool, K=min(150, len(pool)), mode="explore")
                # Entropy only on the shortlist; tiny bias for true candidates
                best, best_H = "", -1.0
                for w in shortlist:
                    H = self._entropy_score(w) + (0.1 if w in self.candidates else 0.0)
                    if H > best_H:
                        best, best_H = w, H
                if best:
                    return best
            # if shortwords exhausted, fall through

        # --- NEW: one-slot fork disambiguation ---
        fork = self._one_slot_fork()
        if fork:
            slot, choices = fork
            # If there are many alternatives at that slot, split aggressively
            if len(choices) >= 4:
                probe = self._pick_fork_probe(slot, choices, max_pack=4)
                if probe:
                    return probe
            # else fall through; a candidate guess may be fine

        # --- small ambiguous set: keep your probe logic ---
        if force_probe_small and 2 <= n <= 7:
            probe = self._pick_probe_cover()
            if probe:
                return probe

        # --- large set (≥ probe_threshold_large): shortlist then entropy over shortlist ---
        if n >= probe_threshold_large:
            pool = [w for w in self.all_words if w not in self.tried]
            shortlist = self._topk_by_freq(pool, K=200, mode="explore")
            if shortlist:
                return max(shortlist, key=self._entropy_score)

        # --- medium set: entropy among candidates (bias for candidates) ---
        best, best_score = "", -1.0
        for w in self.candidates:
            if w in self.tried:
                continue
            ent = self._entropy_score(w) + 0.1
            if ent > best_score:
                best, best_score = w, ent
        if best:
            return best

        # fallback
        pool = (w for w in self.all_words if w not in self.tried)
        return max(pool, key=self._entropy_score, default=self.candidates[0])


# --------- Helpers ---------
def pil_to_tk(img: Image.Image, max_side=280):
    w, h = img.size
    scale = min(1.0, max_side / max(w, h))
    if scale < 1.0:
        img = img.resize((int(w*scale), int(h*scale)), Image.LANCZOS)
    return ImageTk.PhotoImage(img)

def average_rgb(img: Image.Image):
    st = ImageStat.Stat(img.convert("RGB"))
    return tuple(int(round(v)) for v in st.mean[:3])

def _rgb_dist2(a, b):
    dr = a[0] - b[0]; dg = a[1] - b[1]; db = a[2] - b[2]
    return dr*dr + dg*dg + db*db

def classify_rgb(rgb):
    # Returns 'GREEN' | 'YELLOW' | 'GREY' based on nearest target
    candidates = {
        "GREEN": GREENTARGET,
        "YELLOW": YELLOWTARGET,
        "GREY": GREYTARGET,
        "NOWORD": NWTARGET,
    }
    return min(candidates, key=lambda k: _rgb_dist2(rgb, candidates[k]))

def bring_to_front(hwnd):
    if not WIN32_OK:
        raise RuntimeError("pywin32 not available")
    # Restore + bring to foreground
    #win32gui.ShowWindow(hwnd, win32con.SW_RESTORE)
    win32gui.SetForegroundWindow(hwnd)

def get_client_bbox(hwnd):
    """Return (left, top, right, bottom) in screen coords for the client area."""
    if not WIN32_OK:
        raise RuntimeError("pywin32 not available")
    # Client rectangle size
    left, top = win32gui.ClientToScreen(hwnd, (0, 0))
    rect = win32gui.GetClientRect(hwnd)
    right = left + rect[2]
    bottom = top + rect[3]
    return (left, top, right, bottom)

def slice_equal_grid(img: Image.Image, rows=6, cols=5):
    w, h = img.size
    tiles = []
    y = 0
    for r in range(rows):
        y2 = round((r+1) * h / rows)
        x = 0
        for c in range(cols):
            x2 = round((c+1) * w / cols)
            tiles.append(img.crop((x, y, x2, y2)))
            x = x2
        y = y2
    return tiles

# --------- Fullscreen rectangle selector ---------
class RegionSelector(tk.Toplevel):
    def __init__(self, master, on_done):
        super().__init__(master)

        

        self.withdraw()
        self.overrideredirect(True)
        self.attributes("-alpha", 0.25)
        self.attributes("-topmost", True)
        self.geometry(f"{self.winfo_screenwidth()}x{self.winfo_screenheight()}+0+0")
        self.config(bg="black")

        self.canvas = tk.Canvas(self, bg="black", highlightthickness=0, cursor="cross")
        self.canvas.pack(fill="both", expand=True)
        self.start = None
        self.rect = None
        self.on_done = on_done

        self.bind("<Escape>", lambda e: self.cancel())
        self.canvas.bind("<ButtonPress-1>", self.on_press)
        self.canvas.bind("<B1-Motion>", self.on_drag)
        self.canvas.bind("<ButtonRelease-1>", self.on_release)

        self.deiconify()
        self.focus_set()

    def on_press(self, e):
        self.start = (e.x_root, e.y_root)
        self.canvas.delete("all")
        self.rect = None

    def on_drag(self, e):
        if not self.start: return
        x1, y1 = self.start
        x2, y2 = e.x_root, e.y_root
        self.canvas.delete("all")
        self.rect = (min(x1,x2), min(y1,y2), max(x1,x2), max(y1,y2))
        self.canvas.create_rectangle(self.rect[0]-1, self.rect[1]-1, self.rect[2]+1, self.rect[3]+1,
                                     outline="white", width=2)

    def on_release(self, e):
        if not self.rect:
            self.cancel()
            return
        self.finish()

    def cancel(self):
        self.destroy()

    def finish(self):
        bbox = self.rect
        self.destroy()
        if bbox and bbox[2] - bbox[0] > 5 and bbox[3] - bbox[1] > 5:
            try:
                img = ImageGrab.grab(bbox=bbox)
                self.on_done(img, bbox)
            except Exception as ex:
                messagebox.showerror("Error", f"Screen grab failed: {ex}")
        else:
            messagebox.showinfo("Info", "Selection too small.")


    

# --------- Main App ---------
class App(tk.Tk):
    def __init__(self):
        super().__init__()
        with open("./14k.txt", "r", encoding="utf-8") as f:
            self.wordlist = [w.strip().lower() for w in f if len(w.strip()) == 5 and w.strip().isalpha()]
            print(self.wordlist[:10])  # Show first 10 words for debug


        with open("./wordsa.txt", "r", encoding="utf-8") as f:
            self.wordlistshort = [w.strip().lower() for w in f if len(w.strip()) == 5 and w.strip().isalpha()]
            #print(self.wordlist[:10])  # Show first 10 words for debug

        self.title("Region → Wordle tiles (6×5)")
        self.geometry("1000x800")

        self.rows = tk.IntVar(value=6)
        self.cols = tk.IntVar(value=5)

        self.last_bbox = None            # NEW: remember last selection bbox
        self.cropped_img = None
        self.tile_photos = []
        self.roblox_hwnd = None          # NEW: store Roblox window handle

        rows, cols = 6, 5
        self.grid = [[None for _ in range(cols)] for _ in range(rows)]
        # grid[row][col]

        self._worker = None
        self._stop = threading.Event()
        
        # Top bar
        top = ttk.Frame(self); top.pack(fill="x", padx=10, pady=8)
        ttk.Button(top, text="Select Region", command=self.select_region).pack(side="left")

        # NEW: Recapture button (disabled until a region is chosen)
        self.recapture_btn = ttk.Button(top, text="Recapture", command=self.recapture_region, state="disabled")
        self.recapture_btn.pack(side="left", padx=(8,0))

        self.find_rb_btn = ttk.Button(top, text="Find Roblox Window", command=self.find_roblox_hwnd)
        self.find_rb_btn.pack(side="left", padx=(8,0))

        ttk.Label(top, text="Rows").pack(side="left", padx=(12,4))
        ttk.Spinbox(top, from_=1, to=20, width=4, textvariable=self.rows).pack(side="left")
        ttk.Label(top, text="Cols").pack(side="left", padx=(12,4))
        ttk.Spinbox(top, from_=1, to=20, width=4, textvariable=self.cols).pack(side="left")
        ttk.Button(top, text="Slice Again", command=self.slice_again).pack(side="left", padx=12)
        
        # Guess controls
        ttk.Label(top, text="Guess").pack(side="left", padx=(12,4))
        self.guess_var = tk.StringVar(value="")
        ttk.Entry(top, textvariable=self.guess_var, width=8).pack(side="left")
        ttk.Button(top, text="Send Guess", command=self.send_guess).pack(side="left", padx=(6,0))

        # Idle thing
        self.status = tk.StringVar(value="Idle")
        ttk.Label(self, textvariable=self.status).pack(padx=12, pady=12)
        ttk.Button(self, text="Start", command=self.start_worker).pack(pady=4)
        ttk.Button(self, text="Stop", command=self.stop_worker).pack(pady=4)

        # Optional: show bbox text
        self.bbox_var = tk.StringVar(value="")
        ttk.Label(top, textvariable=self.bbox_var).pack(side="left", padx=8)

        # Main panes
        panes = ttk.PanedWindow(self, orient="horizontal")
        panes.pack(fill="both", expand=True, padx=10, pady=8)

        # Left: cropped region
        left = ttk.Frame(panes)
        ttk.Label(left, text="Selected Region").pack(anchor="w")
        self.region_label = ttk.Label(left)
        self.region_label.pack(fill="both", expand=True, pady=6)
        #panes.add(left, weight=1)

        # Right: tiles (scrollable)
        right = ttk.Frame(panes)
        ttk.Label(right, text="Tiles").pack(anchor="w")
        self.tile_canvas = tk.Canvas(right, height=600)
        vsb = ttk.Scrollbar(right, orient="vertical", command=self.tile_canvas.yview)
        self.tile_frame = ttk.Frame(self.tile_canvas)
        self.tile_frame.bind(
            "<Configure>",
            lambda e: self.tile_canvas.configure(scrollregion=self.tile_canvas.bbox("all"))
        )
        self.tile_canvas.create_window((0,0), window=self.tile_frame, anchor="nw")
        self.tile_canvas.configure(yscrollcommand=vsb.set)
        self.tile_canvas.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        panes.add(right, weight=1)

        # Shortcut: F5 to recapture
        self.bind("<F5>", lambda e: self.recapture_region())

    def select_region(self):
        RegionSelector(self, self.on_region_captured)

        # ---- public controls ----
    def start_worker(self):
        if self._worker and self._worker.is_alive():
            self.status.set("Already running…")
            return
        self._stop.clear()
        self._worker = threading.Thread(
            target=self._wordle_worker,
            daemon=True
        )
        self._worker.start()
        self.status.set("Running...")

    def stop_worker(self):
        self._stop.set()
        self.status.set("Stopping...")

    # ---- background logic ----
    def _wordle_worker(self):
        """
        Runs in a background thread.
        Do NOT touch Tkinter widgets here.
        Send messages back via the queue.
        """
        print("Worker started.")
        try:
            while not self._stop.is_set():
                rows, cols = self.rows.get(), self.cols.get()
                solver = WordleSolver(self.wordlist, self.wordlistshort)
                current_row = 0

                # opener = first word in words.txt (you can hardcode a favorite too)
                guess = self.wordlist[14753] 

                while current_row < rows:
                    if self._stop.is_set():
                        break
                    # 1) Send guess to Roblox window
                    #time.sleep(1)
                    time.sleep(0.05)
                    print("Sending guess:", guess)
                    self.send_guess(guess=guess)

                    # 2) Small wait for the game to flip tiles
                    time.sleep(3.5)  # tweak if animation is slower/faster

                    # 3) Read colours (pure)
                    grid = self.grab_and_classify()  # 2D labels
                    colours = grid[current_row]      # current guess row

                    print(f"Row {current_row} guess={guess} colours={colours}")


                    # 3a) Check for invalid guess 
                    if any(c == "NOWORD" for c in colours):
                        print("invalid guess")
                        # find new guess
                        solver.mark_invalid(guess)
                        solver.filter_candidates()
                        guess = solver.pick_best()

                        for i in range(5):
                            time.sleep(0.05)
                            insep.press("backspace")
                        continue # try with new guess

                    # if the guess was legit, update the solver

                    # 4) Update constraints and filter
                    solver.apply_feedback(guess, colours)
                    solver.filter_candidates()

                    # 5) Check solved or pick next guess
                    if all(c == "GREEN" for c in colours):
                        print(f"Solved in {current_row+1} guesses: {guess}")
                        time.sleep(0.5)
                        left, top, right, bottom = get_client_bbox(self.roblox_hwnd)
                        cx = (left + right) // 2
                        cy = int((top + bottom) * 0.6)
                        # move first (absolute coords relative to screen)
                        # move to coordinate
                        insep.move_to(cx, cy)
                        time.sleep(0.05)
                        # press and release manually
                        insep.click(cx, cy, button="right", delay=0.05)
                        time.sleep(0.05)
                        insep.click(cx, cy, button="right", delay=0.05)
                        time.sleep(0.05)

                        time.sleep(3)
                        break

                    next_guess = solver.pick_best()
                    if not next_guess:
                        print("No candidates left. Stopping.")
                        break

                    guess = next_guess
                    current_row += 1

                    # light pacing
                    time.sleep(0.2)




        except Exception as e:
            # report exceptions back to UI
            print(e)
        finally:
            print("Worker stopped.")
            self.status.set("Stopped")

    def send_guess(self, guess=None):
        if not guess:
            guess = (self.guess_var.get() or "").strip()

        if len(guess) == 0:
            messagebox.showinfo("Guess", "Enter a guess first.")
            return
        if not PYAUTO_OK:
            messagebox.showerror("Missing dependency",
                "Sending keys requires pyautogui.\nInstall with:\n  pip install pyautogui")
            return
        if not WIN32_OK or not self.roblox_hwnd:
            messagebox.showinfo("Guess", "Roblox window not selected. Click 'Find Roblox Window' first.")
            return

        try:
            bring_to_front(self.roblox_hwnd)
            time.sleep(0.2)
            # Click the center of client area to ensure focus
            left, top, right, bottom = get_client_bbox(self.roblox_hwnd)
            cx = (left + right) // 2
            cy = (top + bottom) // 2
            pyautogui.click(cx, cy)

            time.sleep(0.2)
            
            for l in guess:
                time.sleep(0.05)
                insep.press(l)
            
            time.sleep(0.05)
            insep.press("enter")
            #pyautogui.typewrite(guess)
            #pyautogui.press("enter")

        except Exception as ex:
            messagebox.showerror("Error", f"Failed to send guess: {ex}")

    def find_roblox_hwnd(self):
        """Try to find a Roblox Player window by title."""
        if not WIN32_OK:
            raise RuntimeError("pywin32 not available")
        targets = []

        def _enum_handler(hwnd, _):
            if not win32gui.IsWindowVisible(hwnd):
                return
            title = win32gui.GetWindowText(hwnd) or ""
            if not title:
                return
            t = title.lower()
            if "roblox" in t or "robloxplayer" in t or "roblox player" in t:
                targets.append(hwnd)

        win32gui.EnumWindows(_enum_handler, None)
        if targets:
            # Prefer the foreground if one matches, else first
            fg = win32gui.GetForegroundWindow()
            self.roblox_hwnd = fg if fg in targets else targets[0]
            print(self.roblox_hwnd)
        return None

    def on_region_captured(self, img: Image.Image, bbox):
        self.last_bbox = bbox                # NEW
        self.bbox_var.set(f"bbox={bbox}")    # NEW (optional label update)
        self.recapture_btn.config(state="normal")   # NEW: enable button
        self.cropped_img = img
        self.show_region()
        self.slice_again()

    # NEW: recapture the same area from the screen
    def recapture_region(self):
        if not self.last_bbox:
            messagebox.showinfo("Info", "No previous selection. Click 'Select Region' first.")
            return
        try:
            img = ImageGrab.grab(bbox=self.last_bbox)
        except Exception as ex:
            messagebox.showerror("Error", f"Screen grab failed: {ex}")
            return
        self.cropped_img = img
        self.show_region()
        self.slice_again()
    
    def grab_and_classify(self):
        """
        Pure: uses self.last_bbox to grab screen and returns a 6x5 grid of labels.
        No Tk calls, no widget updates.
        """
        if not self.last_bbox:
            raise RuntimeError("No bbox set; select a region first.")
        img = ImageGrab.grab(bbox=self.last_bbox)
        tiles = slice_equal_grid(img, rows=self.rows.get(), cols=self.cols.get())

        labels = []

        rows, cols = self.rows.get(), self.cols.get()
        
        for i, timg in enumerate(tiles):
            r = i // cols
            c = i % cols

            # classify this tile
            rgb = average_rgb(timg)
            labels.append(classify_rgb(rgb))

            # render preview
            tkimg = pil_to_tk(timg, max_side=120)
            self.tile_photos.append(tkimg)
            ttk.Label(self.tile_frame, image=tkimg).grid(row=r, column=c, padx=4, pady=4)
            
        


        return [labels[i*cols:(i+1)*cols] for i in range(rows)]

    def show_region(self):
        if not self.cropped_img: return
        tkimg = pil_to_tk(self.cropped_img, max_side=500)
        self.region_label.configure(image=tkimg)
        self.region_label.image = tkimg

    def slice_again(self):
        if not self.cropped_img:
            messagebox.showinfo("Info", "Select a region first.")
            return

        rows = self.rows.get()
        cols = self.cols.get()
        tiles = slice_equal_grid(self.cropped_img, rows=rows, cols=cols)

        # --- classify and build grid ---
        self.grid = [[None for _ in range(cols)] for _ in range(rows)]

        for w in self.tile_frame.winfo_children():
            w.destroy()
        self.tile_photos.clear()

        for i, timg in enumerate(tiles):
            r = i // cols
            c = i % cols

            # classify this tile
            rgb = average_rgb(timg)
            label = classify_rgb(rgb)
            self.grid[r][c] = label

            # render preview
            tkimg = pil_to_tk(timg, max_side=120)
            self.tile_photos.append(tkimg)
            ttk.Label(self.tile_frame, image=tkimg).grid(row=r, column=c, padx=4, pady=4)


def main():
    app = App()
    app.mainloop()

if __name__ == "__main__":
    main()
    
