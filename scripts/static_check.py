#!/usr/bin/env python3
"""Static packaging check (Package Guide v1.3.1 section 21) for a directory or a ZIP. No Lean needed.
usage: static_check.py <dir-or-zip>"""
import sys, os, re, json, zipfile
src = sys.argv[1]
if src.endswith(".zip"):
    z = zipfile.ZipFile(src); names = z.namelist(); read = lambda n: z.read(n).decode()
else:
    names = []
    for r, d, f in os.walk(src):
        for x in f: names.append(os.path.relpath(os.path.join(r, x), src))
    read = lambda n: open(os.path.join(src, n)).read()
top = {n.split("/")[0] for n in names}
prefix = ""
if len(top) == 1 and src.endswith(".zip"): prefix = list(top)[0] + "/"
rel = [n[len(prefix):] for n in names if n.startswith(prefix)]
ok = True
def rep(name, cond, info=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (" " + info if info else ""))
markers = [n for n in rel if os.path.basename(n) in ("lean-toolchain","lakefile.lean","lakefile.toml","lake-manifest.json")]
rep("single project root (markers only at top level)", all("/" not in m for m in markers), str(sorted(markers)))
bad = [n for n in rel if re.search(r"(\.olean|\.ilean|\.o|\.c|\.pyc|\.DS_Store)$", n) or "/.lake/" in "/"+n or n.startswith(".lake/") or "/.git/" in "/"+n or "__pycache__" in n]
rep("no build artifacts / .git / .DS_Store", not bad, str(bad[:5]))
T = json.loads(read(prefix + "AUDIT_TARGETS.json"))
rep("project_root == '.'", T["project_root"] == ".")
srcdir = "Lean"
missing = []
for t in T["targets"]:
    mf = prefix and "" or ""
    path = srcdir + "/" + t["module"].replace(".", "/") + ".lean"
    if path not in rel: path = t["module"].replace(".", "/") + ".lean"
    if path not in rel: missing.append((t["module"], "no file")); continue
    last = t["declaration"].split(".")[-1]
    if not re.search(r"\b(theorem|def|lemma)\s+(?:[\w.]*\.)?" + re.escape(last) + r"\b", read(prefix + path)): missing.append((t["declaration"], "not in file"))
rep("each target declaration found in its module file", not missing, str(missing))
rep("ReviewerCheck present", "Lean/Audit/ReviewerCheck.lean" in rel)
rep("toolchain file", "lean-toolchain" in rel and read(prefix + "lean-toolchain").strip() == "leanprover/lean4:v4.36.0")
rep("lake-manifest.json present", "lake-manifest.json" in rel)
sys.exit(0 if ok else 1)
