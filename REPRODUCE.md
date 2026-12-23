# Reproducing the results

**Shortest route:** With [elan](https://lean-lang.org/install/) and Python 3 available, install the named official Lean release, then replay paper 01 from the collection root. Bash and the usual Unix shell utilities are required for the proof replays (Linux, macOS, or WSL). Pure-Python integrity and exact-check modes do not require Bash.

```sh
elan toolchain install leanprover/lean4:v4.37.1
python3 verify.py 01
```

The first command may need to download the [official Lean 4.37.1 distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.1). Use the **full** distribution, including its `leanchecker`, `leanexport`, `leanchecker-paranoid` and `lean4lean` binaries. If using it without elan, put its `bin` directory on your PATH. No Mathlib, theorem database, downloaded project code, or package installation is required for a replay once the toolchain is installed.

| Command | What it does |
|---|---|
| `python3 verify.py integrity` | Checks the SHA-256 of each supplied proof source, checker, transcript, and TeX source. No Lean, no proof checking. |
| `python3 verify.py 01` | Checks the carry-symmetry result, including the ordinary numeral bridge. |
| `python3 verify.py 02`, `03`, `04`, or `06` | Runs the named paper’s proof suite in a fresh temporary directory. |
| `python3 verify.py main` | Replays all five principal-result suites, one at a time. |
| `python3 verify.py 05` | Replays all four formal parts of Tchuka Ruma: three profiles, all-k cutoff, conditional four-seed obstruction, and infinite-tail results. |
| `python3 verify.py 05-external` | Separately reconstructs and checks the four-seed automaton with Node.js; the script permits up to a 4 GiB V8 heap. |
| `python3 verify.py 07` | Runs the Five Crescents Lean suite and the supplied exact Python checks; the two forms of evidence remain distinct. |
| `python3 verify.py 07-external` | Just the two exact all-angle paper checks and the independent dyadic-box census, in Python. |
| `python3 verify.py all` | Runs all seven numbered targets; add `05-external` separately for the four-seed external coverage check. |

Use Python 3.10+ in normal mode, not `python -O`: the executable certificates use assertions. For less memory on the Great boards and carpet suites, set `JOBS=1`; the larger finite proofs take noticeably longer than the two-module example. Node.js is needed only for the four-seed external calculation in this guide. The runner does not retrieve precompiled project files or write caches into the collection.

**What a pass means.** Lean checks precisely the named formal statements under the definitions in the source. The included original transcripts identify declarations and their axiom inventories. Papers 01, 03, 04 and 06 also export proof objects for the paranoid and independent Lean-in-Lean checkers. Paper 02 kernel-checks the actual route certificates and induction. A passing Python/Node enumeration is separate computational evidence; neither type of pass establishes priority or human review. See the verification paragraphs in the papers for the boundary of each claim.

**Rebuild a manuscript (optional).** From its individual directory, run `pdflatex -no-shell-escape -halt-on-error paper.tex` twice. Use a normal TeX Live or MiKTeX installation with pdfLaTeX, AMS, Latin Modern, geometry and hyperref; the last three papers use booktabs and the carpet diagram also requires TikZ. No shell escape, BibTeX, external images, or private files are needed. The prebuilt PDFs are included for reading; re-typesetting may differ in layout or metadata.

**Two different manifests.** `SOURCE-SHA256.txt` accompanies both the complete collection and the smaller proof-source download. `SHA256SUMS` in the full collection additionally covers PDFs, the static pages and the downloadable ZIP. Both check bytes, not the mathematics. To compare the whole snapshot on Linux, use `sha256sum -c SHA256SUMS`; on macOS, `shasum -a 256 -c SHA256SUMS`.
