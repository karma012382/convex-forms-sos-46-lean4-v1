# Convex Quaternary Sextics Are Sums of Squares

**Kangsu Kim · KΛRMA Research · [ORCID 0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151)**  
Research contact · <KARMA082@proton.me>  
Version 1.0.0 · Code MIT · Paper and documentation CC BY 4.0

Every convex form of degree six in four real variables is a sum of squares of cubic forms. This settles (4,6), the last of the three cases that Mao and Wang call "the next unexplored low-dimensional cases". Our companion paper settles (3,8) and (5,4).

The Lean proof includes the zero polynomial and forms with nontrivial zeros.

[Read the five-page paper](paper/main.pdf) · [LaTeX source](paper/main.tex) ·
[Main theorem](lean/ConvexSextic46/SOS.lean) · [Exact verifier](verify.py)

## Reproduce the finite checks

From the package root with Python 3.10 or newer, run

```sh
python -I -B -X utf8 verify.py
```

The standard-library verifier should end with
`FloatOps=0 CHECKS=21698 BAD=0 EXIT=0`. Run
`python -I -B -X utf8 verify.py --force-fail` to perturb a Gram entry and a
sphere weight in memory. This command should exit with status 1.

The verifier reconstructs the binary interpolation and polarization identities,
checks all 25 positive leading minors in the two Gram matrices, and compares
the Hankel blocks and all 7,056 coefficients of the pure-power response.
It checks the two sphere rules by exact moments, contracts the polynomial
symbolically, and separately evaluates all 26 × 26 quaternion frames at
one pair of integer vectors. It checks the balanced correction and pins
the hashes of all Lean sources, configuration files and `blocks.json`.
The analytic steps, including existence of a binary factorization and
balanced coordinates, are proved in Lean.

## Build the formal proof

With Elan, Git and a POSIX shell, run this line from the package root.
The first run needs access to the pinned dependencies and Mathlib cache.

```sh
cd lean && lake exe cache get && lake build && lake env lean -j1 AxiomCheck.lean
```

The toolchain is Lean 4.35.0. Mathlib v4.35.0 is pinned in
`lean/lake-manifest.json`. Keep this manifest to reproduce the dependency
revisions. With dependencies already built, start at `lake build` inside
`lean/`. To replay the entire library from that directory, run

```sh
lake env leanchecker -v ConvexSextic46
```

To replay just one module, use its full name, for example
`lake env leanchecker -v ConvexSextic46.SOS`.

The public namespace is `ConvexSextic46`. Import `ConvexSextic46` and open
`MvPolynomial` to read the explicit statement below.

```lean
theorem convex_sextic4_sos_explicit (f : MvPolynomial (Fin 4) ℝ) (hf : f.IsHomogeneous 6)
    (hc : ConvexOn ℝ Set.univ fun x : Fin 4 → ℝ => eval x f) :
    ∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin 4) ℝ),
      (∀ i, (s i).IsHomogeneous 3) ∧ f = ∑ i, s i ^ 2
```

`convex_sextic4_sos` packages the same conclusion as `IsSOS46 f`.
`AxiomCheck.lean` restates it with the two hypotheses and prints the
axiom dependencies of all 468 named source declarations and the independent restatement.
Only `propext`, `Classical.choice` and `Quot.sound` are needed.

| Module | Role |
| --- | --- |
| Preliminaries | Spectral squares and homogeneous polynomial identities |
| Real | Singular forms, normalization and the Hessian |
| Binary | Separation and finite-dimensional spectral factorization |
| Finite | Extension from sixth powers by linearity |
| Plane | Polynomial identities, frames and interpolation |
| Gram | Explicit positive square decompositions of orders 14 and 11 |
| Avg | Exact sphere moments and quaternion contractions |
| SOS | Averaging, the balanced correction and both final theorems |

For a balanced convex sextic, `Plane.corrected_sos` proves that
73131075 times the form minus 784112 times its spherical mean times
the sixth power of the norm is a sum of squares.

[Ahmadi and Parrilo, Theorem 5.2](https://arxiv.org/abs/1111.4587) showed that some convex forms of this size have a Hessian that is not a sum of squares, so the theorem reaches forms that the Hessian test cannot certify.

## Context and citation

Mao and Wang list the three cases in [Remark 6.2](https://arxiv.org/abs/2612.18636).
The [companion paper](https://doi.org/10.5281/zenodo.25673474) covers (3,8) and (5,4).
See [CITATION.cff](CITATION.cff) for citation metadata.

## Licenses

The Lean and Python code, build files and coefficient data are licensed under
the [MIT License](LICENSE). The manuscript, including its LaTeX source and PDF,
and the documentation are licensed under [CC BY 4.0](LICENSE-PAPER).

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm

## Rebuilding the paper and checking the archive

To rebuild the paper, run `cd paper && pdflatex main.tex && pdflatex main.tex`.
For the distributed files, run `sha256sum -c SHA256SUMS.txt` from the package
root before rebuilding. The manifest covers every distributed file except itself.

## AI-Assistance Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.
