import sys
import os
from dataclasses import dataclass, field
from typing import Dict, List, Tuple, Optional, Set
from pathlib import Path

import numpy as np
from PIL import Image, ImageOps

# Try to import pytesseract if available (optional OCR)
try:
    import pytesseract  # requires Tesseract installed on the system
    OCR_AVAILABLE = True
except Exception:
    OCR_AVAILABLE = False

GridState = List[List[Tuple[str, str]]]  # rows of (letter, state) where state in {"correct","present","absent"}

# --- Canonical Wordle (dark theme) colors (approx) ---
# We'll classify each tile by comparing its average HSV color to these anchors.
# If your screenshots look different, adjust these anchors or the thresholds.
WORDLE_COLORS_RGB = {
    "correct": (83, 141, 78),   # green
    "present": (165, 140, 28),  # yellow
    "absent":  (58, 58, 60),    # gray
    # For empty tiles, the board background (dark). We'll detect as "unknown".
}

def rgb_to_hsv_np(rgb):
    """Convert an RGB tuple/list to HSV (values 0-1)."""
    rgb_arr = np.array(rgb, dtype=np.float32) / 255.0
    r, g, b = rgb_arr
    mx = max(rgb_arr)
    mn = min(rgb_arr)
    df = mx - mn
    if df == 0:
        h = 0.0
    elif mx == r:
        h = (60 * ((g - b) / df) + 360) % 360
    elif mx == g:
        h = (60 * ((b - r) / df) + 120) % 360
    else:
        h = (60 * ((r - g) / df) + 240) % 360
    s = 0.0 if mx == 0 else df / mx
    v = mx
    return (h / 360.0, s, v)

WORDLE_COLORS_HSV = {k: rgb_to_hsv_np(v) for k, v in WORDLE_COLORS_RGB.items()}

def hsv_distance(a, b, w_h=3.0, w_s=1.5, w_v=1.0):
    """Weighted distance between HSV triples (circular hue)."""
    dh = min(abs(a[0]-b[0]), 1-abs(a[0]-b[0]))
    ds = abs(a[1]-b[1])
    dv = abs(a[2]-b[2])
    return (w_h*dh)**2 + (w_s*ds)**2 + (w_v*dv)**2

def classify_tile_color(avg_rgb) -> str:
    """Return 'correct' | 'present' | 'absent' | 'unknown' given an average tile color."""
    hsv = rgb_to_hsv_np(avg_rgb)
    best_label, best_d = None, 1e9
    for label, anchor in WORDLE_COLORS_HSV.items():
        d = hsv_distance(hsv, anchor)
        if d < best_d:
            best_label, best_d = label, d
    # Heuristic threshold: if the best match is too far, call it unknown (empty tile / header).
    # Tuned conservatively.
    if best_d > 0.12:
        return "unknown"
    return best_label

def extract_grid(image: Image.Image, max_rows: int = 6, cols: int = 5) -> List[Image.Image]:
    """Heuristically find a 5x6 grid of tiles (return list of tile images row-major).
    Approach: we scan for square-ish dark borders typical of Wordle tiles by building a coarse regular grid.
    If we fail to detect lines robustly, we fallback to slicing a central area into a 6x5 grid.
    """
    w, h = image.size
    # Focus on the central region where the board usually is.
    pad_w, pad_h = int(0.08*w), int(0.16*h)
    board = image.crop((pad_w, pad_h, w - pad_w, h - pad_h))

    bw, bh = board.size
    # We'll assume a 6x5 regular grid; compute tile size by dividing, with small margins.
    tile_w = bw // (cols + 0)   # rough
    tile_h = bh // (max_rows + 1)  # +1 to skip potential header row above
    size = min(tile_w, tile_h)

    tiles = []
    # Start slightly below top to avoid the "TRIAL" header (if present)
    start_y = int(size * 0.8)

    for r in range(max_rows):
        y = start_y + r * size
        row_tiles = 0
        for c in range(cols):
            x = int((bw - cols*size)/2) + c * size
            tile = board.crop((x, y, x + size, y + size))
            tiles.append(tile)
            row_tiles += 1
        if row_tiles < cols:
            break
    return tiles

def average_rgb(img: Image.Image) -> Tuple[int,int,int]:
    arr = np.array(img.convert("RGB"))
    # Ignore a 1px border (often dark lines)
    if arr.shape[0] > 4 and arr.shape[1] > 4:
        arr = arr[2:-2, 2:-2]
    avg = arr.mean(axis=(0,1))
    return tuple(int(x) for x in avg)

def ocr_letter(tile: Image.Image) -> Optional[str]:
    """OCR a single letter from a tile. Returns None on failure."""
    # Preprocess: upscale, high-contrast, invert-if-needed
    img = tile.convert("L")
    img = ImageOps.autocontrast(img)
    w, h = img.size
    img = img.resize((w*3, h*3), Image.NEAREST)
    if not OCR_AVAILABLE:
        return None
    try:
        txt = pytesseract.image_to_string(img, config="--psm 10 -c tessedit_char_whitelist=ABCDEFGHIJKLMNOPQRSTUVWXYZ")
        txt = txt.strip().upper()
        if len(txt) == 1 and txt.isalpha():
            return txt
        # Sometimes Tesseract returns noise like 'I\n\x0c'
        txt = ''.join([ch for ch in txt if ch.isalpha()]).upper()
        if len(txt) == 1:
            return txt
        return None
    except Exception:
        return None

def parse_screenshot(path: str, rows: int = 6, cols: int = 5) -> GridState:
    img = Image.open(path).convert("RGB")
    tiles = extract_grid(img, max_rows=rows, cols=cols)
    grid: GridState = []
    # Walk row-major tiles
    for r in range(rows):
        row: List[Tuple[str,str]] = []
        empty_row = True
        for c in range(cols):
            idx = r*cols + c
            if idx >= len(tiles):
                continue
            t = tiles[idx]
            avg = average_rgb(t)
            status = classify_tile_color(avg)  # correct/present/absent/unknown
            letter = ocr_letter(t) or "?"      # unknown if OCR failed
            if status != "unknown":
                empty_row = False
            row.append((letter, status))
        if not row:
            continue
        # Only keep rows that contain at least one non-unknown tile (skip empty board rows)
        if not all(s=="unknown" for _, s in row):
            grid.append(row)
    return grid

# --- Constraint model for Wordle ---
@dataclass
class WordleConstraints:
    must_include: Dict[str, int] = field(default_factory=dict)   # lower bound counts for letters
    max_include: Dict[str, int] = field(default_factory=dict)    # optional: upper bounds when absents shown after multiples
    fixed_positions: Dict[int, str] = field(default_factory=dict)  # pos -> letter (0..4)
    banned_positions: Dict[int, Set[str]] = field(default_factory=lambda: {i:set() for i in range(5)})  # pos -> letters not allowed
    excluded: Set[str] = field(default_factory=set)  # letters not in word at all (unless constrained by duplicates)

    def update_from_row(self, row: List[Tuple[str,str]]):
        # Count seen letters in this row by status
        present_counts: Dict[str, int] = {}
        guessed_counts: Dict[str, int] = {}

        for pos, (letter, status) in enumerate(row):
            if not letter or not letter.isalpha():
                continue
            letter = letter.lower()
            guessed_counts[letter] = guessed_counts.get(letter, 0) + 1

            if status == "correct":
                self.fixed_positions[pos] = letter
                present_counts[letter] = present_counts.get(letter, 0) + 1
            elif status == "present":
                self.banned_positions[pos].add(letter)
                present_counts[letter] = present_counts.get(letter, 0) + 1
            elif status == "absent":
                # We'll process after we tally present_counts for duplicates.
                pass

        # Update minimum counts (must_include) based on present/correct
        for ch, cnt in present_counts.items():
            self.must_include[ch] = max(self.must_include.get(ch, 0), cnt)

        # Absents: if a letter was never present/correct in this row, mark excluded;
        # otherwise we may set an upper bound if guessed multiple times.
        for pos, (letter, status) in enumerate(row):
            if not letter or not letter.isalpha():
                continue
            ch = letter.lower()
            if status == "absent":
                if ch not in present_counts:
                    self.excluded.add(ch)
                else:
                    # Upper bound = exactly the present_count across all guesses
                    self.max_include[ch] = min(self.max_include.get(ch, 5), present_counts[ch]) if ch in self.max_include else present_counts[ch]

    def accepts(self, word: str) -> bool:
        word = word.lower()
        if len(word) != 5 or not word.isalpha():
            return False

        # Exclusions first
        for ch in word:
            if ch in self.excluded:
                return False

        # Fixed positions
        for pos, ch in self.fixed_positions.items():
            if word[pos] != ch:
                return False

        # Banned positions
        for pos in range(5):
            if word[pos] in self.banned_positions[pos]:
                return False

        # Letter counts
        from collections import Counter
        c = Counter(word)
        for ch, min_cnt in self.must_include.items():
            if c.get(ch, 0) < min_cnt:
                return False
        for ch, max_cnt in self.max_include.items():
            if c.get(ch, 0) > max_cnt:
                return False
        return True

def load_wordlist() -> List[str]:
    candidates: List[str] = []
    # Try system dictionary
    paths = [
        "/words.txt"
    ]
    for p in paths:
        if Path(p).exists():
            with open(p, "r", encoding="utf-8", errors="ignore") as f:
                for w in f:
                    w = w.strip()
                    if len(w) == 5 and w.isalpha() and w.islower():
                        candidates.append(w)
                    elif len(w) == 5 and w.isalpha() and w.isupper():
                        candidates.append(w.lower())
            break
    if not candidates:
        # Fallback mini list
        candidates = [
            "raise","arise","irate","stare","stair","slate","crane","trace","adieu","ratio",
            "alert","later","alter","ultra","trail","trial","train","plain","grain","brain",
            "chair","share","shame","phase","phone","table","cable","tribe","trice","price",
            "pride","prize","glare","flare","flair","clair","claim","acrid","lucid","vital",
            "viral","moral","modal","model","trope","probe","brine","shine","whine","spine",
            "snipe","snare","snore","shore","score","scare","scent","scene","scoop","scone"
        ]
    return sorted(list(set(candidates)))

def rank_words(words: List[str]) -> List[Tuple[str, float]]:
    """Score words by (1) letter frequency across the candidate set (2) unique-letter bonus."""
    from collections import Counter
    if not words:
        return []
    pos_counts = [Counter() for _ in range(5)]
    for w in words:
        for i,ch in enumerate(w):
            pos_counts[i][ch] += 1
    scores: List[Tuple[str,float]] = []
    for w in words:
        s = 0.0
        used = set()
        for i, ch in enumerate(w):
            s += pos_counts[i][ch]
            if ch not in used:
                s += 0.1  # tiny unique-letter bonus
                used.add(ch)
        scores.append((w, s))
    scores.sort(key=lambda x: x[1], reverse=True)
    return scores

def grid_to_constraints(grid: GridState) -> WordleConstraints:
    cons = WordleConstraints()
    for row in grid:
        cons.update_from_row(row)
    return cons

def pretty_grid(grid: GridState) -> str:
    lines = []
    for r, row in enumerate(grid):
        parts = []
        for letter, status in row:
            ch = letter if letter != "?" else "_"
            if status == "correct":
                tag = "G"
            elif status == "present":
                tag = "Y"
            elif status == "absent":
                tag = "X"
            else:
                tag = "."
            parts.append(f"{ch}:{tag}")
        lines.append(f"Row {r+1}: " + " ".join(parts))
    return "\n".join(lines)

def describe_constraints(cons: WordleConstraints) -> str:
    def dict_fmt(d): return ", ".join(f"{k}:{v}" for k,v in sorted(d.items()))
    def banned_fmt(bp): return "; ".join(f"{i}:{''.join(sorted(list(v)))}" for i,v in bp.items() if v)
    return (
        f"Fixed positions: {cons.fixed_positions or '{}'}\n"
        f"Must include (mins): {{{dict_fmt(cons.must_include)}}}\n"
        f"Max include (caps): {{{dict_fmt(cons.max_include)}}}\n"
        f"Excluded letters: {''.join(sorted(list(cons.excluded))) or '(none)'}\n"
        f"Banned positions: {banned_fmt(cons.banned_positions) or '(none)'}"
    )

def main(path = ""):

    grid = parse_screenshot(path)

    if not grid:
        print("Could not parse any filled rows; try cropping to the board or adjust thresholds.")
        sys.exit(0)

    # If letters couldn't be OCR'd, allow optional manual input for each parsed row.
    any_unknown = any(letter == "?" for row in grid for letter, _ in row)
    if any_unknown and not OCR_AVAILABLE:
        print("OCR not available. Please type the letters for each detected row (5 letters, no spaces).")
        new_grid: GridState = []
        for r, row in enumerate(grid):
            statuses = [s for _, s in row]
            # Only prompt if at least one tile has a non-unknown status (i.e., a real attempt)
            if all(s == "unknown" for s in statuses):
                continue
            print(f"Row {r+1} statuses: {statuses}")
            typed = input(f"Row {r+1} letters: ").strip().upper()
            if len(typed) != 5 or not typed.isalpha():
                print("Invalid input; skipping row.")
                continue
            new_row = [(typed[i], statuses[i]) for i in range(5)]
            new_grid.append(new_row)
        if new_grid:
            grid = new_grid

    print("=== Parsed Grid ===")
    print(pretty_grid(grid))

    cons = grid_to_constraints(grid)
    print("\n=== Constraints ===")
    print(describe_constraints(cons))

    words = load_wordlist()
    candidates = [w for w in words if cons.accepts(w)]
    ranked = rank_words(candidates)[:20]

    print(f"\n=== {len(candidates)} Candidate words (top 20 shown) ===")
    for w, s in ranked:
        print(f"{w}  ({s:.1f})")

if __name__ == "__main__":
    main("./a.png")