import tkinter as tk
from tkinter import ttk, filedialog, messagebox
import os

# ---------------- Helpers ----------------

def _normalize_letters(s: str) -> set[str]:
    """Return lowercase set of alphabetic chars."""
    return set(ch for ch in (s or "").lower() if ch.isalpha())

def filter_words_by_allowed_sets(words, allowed_sets, include_letters, exclude_letters):
    """
    words: list of candidate words
    allowed_sets: list of 5 sets (each slot's allowed letters)
    include_letters: set of required letters
    exclude_letters: set of banned letters
    """
    out = []
    for w in words:
        if len(w) != 5: 
            continue
        wl = w.lower()
        # excludes
        if any(ch in wl for ch in exclude_letters):
            continue
        # positions
        bad_pos = False
        for i, allowed in enumerate(allowed_sets):
            if allowed and wl[i] not in allowed:
                bad_pos = True
                break
        if bad_pos:
            continue
        # includes
        if any(ch not in wl for ch in include_letters):
            continue
        out.append(wl)
    return out

# ---------------- GUI ----------------

class PossibleWordsTool(tk.Tk):
    def __init__(self, default_path="14k.txt"):
        super().__init__()
        self.title("Wordle Possible Words Finder")
        self.geometry("560x560")

        # model
        self.words = []
        self.word_file = tk.StringVar(value=default_path)
        self.pos_vars = [tk.StringVar() for _ in range(5)]
        self.include_var = tk.StringVar()
        self.exclude_var = tk.StringVar()

        # --- file controls ---
        top = ttk.Frame(self); top.pack(fill="x", padx=10, pady=(10,6))
        ttk.Label(top, text="Word list:").pack(side="left")
        ttk.Entry(top, textvariable=self.word_file, width=32).pack(side="left", padx=6)
        ttk.Button(top, text="Browse…", command=self._browse_file).pack(side="left")
        ttk.Button(top, text="Load", command=self._load_words).pack(side="left", padx=(6,0))

        # --- slot letters ---
        lab = ttk.Label(self, text="Allowed letters per slot (leave blank = any):")
        lab.pack(anchor="w", padx=10, pady=(6,2))
        grid = ttk.Frame(self); grid.pack(padx=10, pady=(2,6))
        for i in range(5):
            f = ttk.Frame(grid); f.grid(row=0, column=i, padx=4)
            ttk.Label(f, text=f"Pos {i+1}").pack()
            ttk.Entry(f, textvariable=self.pos_vars[i], width=8).pack()

        # --- include/exclude ---
        ie = ttk.Frame(self); ie.pack(fill="x", padx=10, pady=(2,6))
        ttk.Label(ie, text="Include letters (must appear):").grid(row=0, column=0, sticky="w")
        ttk.Entry(ie, textvariable=self.include_var, width=18).grid(row=0, column=1, padx=6)
        ttk.Label(ie, text="Exclude letters:").grid(row=0, column=2, sticky="w", padx=(12,0))
        ttk.Entry(ie, textvariable=self.exclude_var, width=18).grid(row=0, column=3, padx=6)

        # --- actions ---
        act = ttk.Frame(self); act.pack(fill="x", padx=10, pady=(4,6))
        ttk.Button(act, text="Filter", command=self._run_filter).pack(side="left")
        self.count_var = tk.StringVar(value="0 matches")
        ttk.Label(act, textvariable=self.count_var).pack(side="right")

        # --- results ---
        res = ttk.Frame(self); res.pack(fill="both", expand=True, padx=10, pady=(2,10))
        self.listbox = tk.Listbox(res, height=20, font=("Courier", 12))
        self.listbox.pack(side="left", fill="both", expand=True)
        sb = ttk.Scrollbar(res, orient="vertical", command=self.listbox.yview)
        sb.pack(side="right", fill="y")
        self.listbox.configure(yscrollcommand=sb.set)

        # auto-load if file exists
        if os.path.isfile(self.word_file.get()):
            self._load_words()

        # Enter key triggers filter
        self.bind("<Return>", lambda e: self._run_filter())

    def _browse_file(self):
        p = filedialog.askopenfilename(title="Choose word list (one per line)")
        if p:
            self.word_file.set(p)

    def _load_words(self):
        try:
            with open(self.word_file.get(), "r", encoding="utf-8") as f:
                self.words = [w.strip().lower() for w in f if w.strip()]
            messagebox.showinfo("Loaded", f"Loaded {len(self.words)} words.")
        except Exception as e:
            messagebox.showerror("Error", f"Failed to load file: {e}")
            self.words = []

    def _run_filter(self):
        if not self.words:
            messagebox.showinfo("Info", "No words loaded.")
            return
        allowed_sets = [_normalize_letters(v.get()) for v in self.pos_vars]
        include_letters = _normalize_letters(self.include_var.get())
        exclude_letters = _normalize_letters(self.exclude_var.get())
        matches = filter_words_by_allowed_sets(self.words, allowed_sets,
                                               include_letters, exclude_letters)
        self.listbox.delete(0, "end")
        for w in matches:
            self.listbox.insert("end", w)
        self.count_var.set(f"{len(matches)} matches")

# ---------------- main ----------------

if __name__ == "__main__":
    app = PossibleWordsTool()
    app.mainloop()
