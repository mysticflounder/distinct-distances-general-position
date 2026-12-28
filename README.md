# Distinct distances in general position: 41n ≤ 108D + 32

**Theorem.** Let P be a set of n ≥ 2 points in the plane, with no three
points collinear and no four points concyclic, and let D be the number of
distinct distances between its points. Then

    41n ≤ 108D + 32,   and so   D > (41/108)n − 3/10.

In particular D > 3n/8 for every n ≥ 65.

Every circle centred at a point of such a set holds at most three other
points, so D ≥ (n − 1)/3. The theorem improves the coefficient 1/3 to
41/108 ≈ 0.3796.

The proof shows that a set with few distances lies in an annulus around its
centre of mass. It then gives a price to every circle around every point. The
prices have a nonnegative total, and each single price obeys a local upper
bound. The local bound is a finite check of integer inequalities in 1980
cases. Everything else is proved on paper. The Lean 4 kernel checks the
complete proof, with the finite check.

**Status:** version 2.0.2 (December 2026), not peer reviewed. Archived at
Zenodo: [doi:10.5281/zenodo.23680960](https://doi.org/10.5281/zenodo.23680960)
(all versions). The paper is written for readers with an undergraduate
background.

**Earlier versions.** Versions 2.0.1 and 2.0.2 correct the related work, Figure 3 and
the remarks of version 2.0.0; the theorem and its proof are unchanged. Versions 1.0.0 to 1.0.2 proved D > (1/3 + 1/40)n for
n ≥ 10⁴ by a different method. Their paper, certificate, verifier and Lean
proof are at the tag `v1.0.2` and at
[doi:10.5281/zenodo.23706854](https://doi.org/10.5281/zenodo.23706854).

## Contents

| Path | Contents |
|---|---|
| `paper/distinct-distances-general-position.pdf` | the paper |
| `paper/distinct-distances-general-position.tex` | its LaTeX source |
| `paper/figures/` | the figures (PDF), the programs that draw them (`src/`) and `build.sh` |
| `certificate/shell-bound-refined.json` | the price table and the constants, as integers |
| `verifier/check_paper_conditions.py` | checks the conditions (C1)–(C5) as printed in the paper |
| `verifier/shell_witness.py` | helper that computes the numbers in (C1)–(C5) |
| `verifier/audit_shell_bound.py` | second program, with its own bounds; its only input is `shell-bound-refined.json` |
| `lean/` | Lean 4 proof of the theorem |

## Build the paper

```sh
cd paper
latexmk -pdf distinct-distances-general-position.tex
```

To redraw the figures, run `paper/figures/build.sh`. It needs
[uv](https://docs.astral.sh/uv/) (Python with matplotlib and numpy runs in a
throwaway environment) and a TeX installation.

## Check the price table

The programs use only the Python standard library and exact arithmetic.

```sh
python3 -B verifier/check_paper_conditions.py certificate/shell-bound-refined.json
python3 -I -B verifier/audit_shell_bound.py certificate/shell-bound-refined.json
```

Each one uses about 20 s of CPU time and stops with an error if a condition
fails. The SHA-256 of `shell-bound-refined.json` is
`37329ae42ae3a5d963dc994c9e54ff49c3c2dce823d85d17befdd120c51c6959`.

The table was found by linear programming and rounded to integers. The search
program is not part of this repository and has no part in the proof.

## Check the Lean proof

Toolchain: Lean `v4.33.1`, Mathlib `v4.33.1`, and
[lean-formalizations](https://github.com/mysticflounder/lean-formalizations)
at commit `dd46c17`, as pinned in `lean/lake-manifest.json`.

```sh
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The final statement is

```lean
theorem Esgk.distinctDistances_refined_shell_integer (S : Finset Point)
    (hgp : InGeneralPosition S) (hn : 2 ≤ S.card) :
    41 * S.card ≤ 108 * distinctDistances S + 32
```

`CheckAxioms.lean` prints its axioms: `propext`, `Classical.choice` and
`Quot.sound`. The proof uses no `sorry` and no `native_decide`. The 1980
cases are checked by `decide +kernel`.

The Lean files are copied without change from the research repository in
which the proof was developed. Their comments cite research notes by file
name (`docs/...`). Those notes are not part of this repository. The paper is
the reference for the mathematics.

## License

- The paper text and the figures (`paper/`, except the programs in
  `paper/figures/src/` and `paper/figures/build.sh`)
  are licensed under [CC BY 4.0](paper/LICENSE).
- The programs, the price table, the Lean sources and the figure programs are licensed under the [Apache License 2.0](LICENSE).

## Citation

Adam McKenna, *Distinct distances in general position: an explicit
improvement of the bound n/3*, preprint, December 2026,
doi:10.5281/zenodo.23680960,
https://github.com/mysticflounder/distinct-distances-general-position.

The DOI 10.5281/zenodo.23680960 resolves to the latest version. The DOI of
version 1.0.2 alone is 10.5281/zenodo.23706854.

## Use of AI

AI agents, among them ChatGPT 6.0 Astra (OpenAI) and Claude (Anthropic),
developed the arguments, the
certificate and its verifier, wrote the Lean definitions and proofs, and wrote
the text with the author, under the direction of the author.
