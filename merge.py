# merge wordle list with big list
with open("14k.txt") as f:
    wordle = {w.strip().lower() for w in f if len(w.strip()) == 5}

with open("alpha.txt") as f:
    big = {w.strip().lower() for w in f if len(w.strip()) == 5}

merged = sorted(wordle | big)  # union of sets

with open("merged_words.txt", "w") as f:
    f.write("\n".join(merged))