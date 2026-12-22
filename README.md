# Bell Locality of Two-Qubit Werner States under Arbitrary General Measurements

Samuil Petkov · Department of Physics, École normale supérieure, Université PSL · 21 December 2026

[Corrected paper](paper/main.pdf) · [Hexagon v1](https://hexagonmath.org/2612.05955v1) · [LaTeX](paper/main.tex) · [Lean library](lean/WernerPovmLhv.lean) · [Lean replay](lean/lean_replay.log) · [Exact verifier](verification/verify_werner_povm.py) · [Verification replay](verification/verify_qsqrt5_replay.log)

The PDF and LaTeX source here correct reference [15] in Hexagon v1. They give Dave Goel’s full paper title, correct his initial and link to the December 17 Zenodo release. The results are unchanged.

## Reading the result

The comparison with the independent mixture uses fixed visibility inputs. Its upper limit changes with the inputs. The finite-model certificate is checked outside Lean.

## Main result

For the canonical two-qubit Werner state
$$\rho_v = v\lvert\Psi^-\rangle\langle\Psi^-\rvert + (1 - v)\frac{I_4}{4}, \qquad v \in [0,1],$$
we construct an explicit finite local hidden-variable (LHV) model reproducing the Born-rule joint distribution
$$P_v(i, j \mid A, B) = \operatorname{Tr}\bigl[(E_i \otimes F_j)\rho_v\bigr] = \alpha_i \beta_j (1 - v\,\mathbf{n}_i \cdot \mathbf{m}_j)$$
for **all** pairs of arbitrary finite-outcome qubit POVMs $(A, B)$ on both parties for every visibility
$$0 \le v \le \frac{157991}{250000} = 0.631964 \qquad \left(v_{\mathrm{cert}} = \frac{7182277825536}{11365009196875} = 0.631964101490\ldots\right).$$

The proof is completely self-contained. It imports no external projective-measurement or quadratic-moment certificates and performs all algebraic and geometric verification in exact quadratic-field arithmetic $\mathbb{Q}(\sqrt{5})$ with zero floating-point operations and zero interval enclosures.

Three mechanisms produce the bound:

1. **Correlated icosahedral hidden-variable space.** Instead of taking an independent convex mixture of a projective branch and a spherical/quadratic branch, a single $\tau$-symmetric hidden variable on $12{,}000$ states carries $61$ projective sign axes, a $3$-component dipole, and $5$ traceless quadratic features satisfying the exact $I_{60}$ spherical $2$-design identity $\sum_{g \in I_{60}} B_5(g^T \mathbf{u}) = \mathbf{0}$.
2. **Scaled finite-vertex reduction on $Q_{122}$.** An $I_h$-invariant $122$-vertex circumscribed polytope $Q_{122} \subset \mathbb{Q}(\sqrt{5})^3$ with Euler-tight simplicial boundary ($V = 122$, $E = 360$, $F = 240 = 2V - 4$, $\chi = 2$) satisfies $s B^3 \subset \operatorname{int}(Q_{122})$ at $s = 31251/31250 = 1.000032$. Scaling physical Bloch vectors by $s$ maps arbitrary finite-outcome qubit POVMs (arbitrary outcome counts and ranks $0,1,2$) into $\mathcal{P}_{Q_{122}}$, whose $922{,}571$ extreme points ($61$ binary, $2{,}240$ ternary, $920{,}270$ quaternary) partition into $7{,}971$ canonical $I_h$-orbits while boosting certified visibility by $s^2$.
3. **Independent-$I_h$ equivariance and rotation-invariant rank-one absorption.** Independent party rotations $(G_A, G_B) \in I_h \times I_h$ act by contragredient dual transport ($\boldsymbol{\varepsilon}'_i = T_{G_A}^{-1}\boldsymbol{\varepsilon}_i$, $\mathbf{b}'_j = T_{G_B}^T\mathbf{b}_j$). Controlling all residual and coefficient blocks via $O(3)$-invariant Euclidean and Frobenius norms ($e = 1209/10^9$, $|\gamma_{jm}|/\beta_j < 1$, $\|\mathbf{c}_j\|_2/\beta_j < 17/10$, $\|H(\mathbf{Q}_j)\|_F/\beta_j < 19/10$) yields the exact rotation-safe absorption constant $\Sigma_{\mathrm{safe}} = 4832373/40000000000 = 0.000120809325$ and exact visibility $v_{\mathrm{cert}} = ((79/125)\,s^2)/(1 + \Sigma_{\mathrm{safe}}) > 157991/250000$.

## Reproduce

### 1. Fast integrity check (stdlib Python 3, < 1 s)

From the repository root, check every SHA-256 digest in [SHA256SUMS.txt](SHA256SUMS.txt), bind all Lean source/config files to [lean/lean_replay.log](lean/lean_replay.log), bind all exact $\mathbb{Q}(\sqrt{5})$ inputs to [verification/verify_qsqrt5_replay.log](verification/verify_qsqrt5_replay.log), and check for zero forbidden Lean tokens:

```text
python -B verification/verify_bundle.py
```

A successful integrity check confirms archive bindings and recorded logs; it does not re-execute Lean or the $7{,}971$-orbit replay.

### 2. Full zero-float exact $\mathbb{Q}(\sqrt{5})$ certificate replay and tamper tests

Requires Python 3.9+ and NumPy (integer/object arrays only; zero floating-point arithmetic, zero `assert` statements so `-O` cannot skip any check):

```text
python3 -B -O verification/verify_werner_povm.py \
  --model verification/data/qsqrt5_122vert_model.json \
  --alice verification/data/alice_122_632.bin \
  --bob verification/data/bob_122_632_final.bin \
  --vA 6672/10000 \
  --rEff 47095/100000 \
  --vTot 632/1000 \
  --vTarget 157991/250000 \
  --inradius 31251/31250 \
  --fraction-crosscheck 20 \
  --workers 32 \
  --self-test
```

This replays all six verification stages from raw JSON and binary certificates, runs an independent zero-NumPy pure-`Fraction` cross-check on 20 Alice and Bob orbits across 40 $\pm$-state pairs, and runs all 9 stage-pinned tamper-rejection and independent-rotation regression tests (including the orbit `#2605` / $G_{11}$ counterexample from Remark 1 of the paper). Recorded verbatim output: [verification/verify_qsqrt5_replay.log](verification/verify_qsqrt5_replay.log).

### 3. Fresh Lean 4.31.0 build, axiom audit, and kernel replay

Install Lean via `elan`; the package is pinned to `leanprover/lean4:v4.31.0` and [Mathlib revision `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`](https://github.com/leanprover-community/mathlib4/tree/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f):

```text
cd lean
lake exe cache get
bash run_lean_verification.sh
```

Equivalently, run `lake build`, `lake env lean VerifyAxioms.lean`, and `lake env leanchecker --verbose` on each module (`WernerPovmLhv.Q5`, `WernerPovmLhv.I60Design`, `WernerPovmLhv.PolytopeQ122`, `WernerPovmLhv.CoupledLhv`, `WernerPovmLhv`). All 57 public theorems compile with zero errors, zero warnings, zero forbidden tokens, and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`, or none). Recorded verbatim output: [lean/lean_replay.log](lean/lean_replay.log).

### 4. Figures and PDF manuscript

```text
python -B paper/make_figures.py
cd paper
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

## Formal coverage and trust boundary

To keep the trust boundary explicit, the proof is split into two exact tiers:

| Paper result | Lean 4.31.0 declarations | Module |
| --- | --- | --- |
| Exact $\mathbb{Q}(\sqrt{5})$ and $\mathbb{Z}[\sqrt{5}]$ arithmetic and sound sign tests | `Q5.toReal_mul`, `Q5.isPosBool_sound`, `Q5.isNonnegBool_sound`, `Z5.isPosBool_sound`, `Z5.isNonnegBool_sound` | [Q5.lean](lean/WernerPovmLhv/Q5.lean), [I60Design.lean](lean/WernerPovmLhv/I60Design.lean) |
| $I_{60} \subset SO(3)$ distinctness and universal symbolic spherical $2$-design | `i60_length`, `i60_all_distinct`, `i60_all_SO3`, `i60_exact_2design_all5` | [I60Design.lean](lean/WernerPovmLhv/I60Design.lean) |
| $Q_{122}$ Euler-tight simplicial boundary closure and strict inradius $s = 31251/31250$ | `q122_counts`, `q122_all_verts_distinct`, `q122_antipodal`, `q122_all_240_faces_supporting`, `q122_all_240_faces_exact_three_incident`, `q122_closed_oriented_surface`, `q122_all_240_faces_contain_scaled_ball`, `halfspace_contains_scaled_ball` | [PolytopeQ122.lean](lean/WernerPovmLhv/PolytopeQ122.lean) |
| Arbitrary-POVM scaled post-processing, extreme-point convex lift, and visibility monotonicity | `scaled_finite_vertex_povm_reduction`, `convex_combination_lhv_lift`, `scaled_lhv_postprocessing_arbitrary_povm`, `werner_lhv_white_noise_mix` | [PolytopeQ122.lean](lean/WernerPovmLhv/PolytopeQ122.lean) |
| $4 \times 4$ Werner Born rule, $\tau$-symmetric expectation, simplex projection | `werner_singlet_born_rule`, `tau_symmetric_expectation_decomp`, `simplex_proj_valid` | [CoupledLhv.lean](lean/WernerPovmLhv/CoupledLhv.lean) |
| Independent $I_h \times I_h$ pullback equivariance, dual transport, and quadrupole conjugation | `independent_pullback_preserves_lhv_validity`, `bob_dual_feature_transport`, `alice_inverse_moment_transport`, `bob_quad_form_eq_B5`, `quad_form_transpose_action`, `conj_preserves_symm_traceless` | [CoupledLhv.lean](lean/WernerPovmLhv/CoupledLhv.lean) |
| $O(3)$-invariant Frobenius and Euclidean transport bounds | `alice_bob_quad_trace_pairing`, `alice_quad_frob_bound`, `frob_rotation_invariance_3x3`, `alice_rotated_quad_bounds`, `bob_rotated_quad_bounds`, `alice_rotated_dipole_bounds`, `bob_rotated_dipole_bounds` | [CoupledLhv.lean](lean/WernerPovmLhv/CoupledLhv.lean) |
| Rank-one residual absorption, exact rational bound, and master arbitrary-POVM reduction | `coupled_lhv_rank1_absorption`, `coupled_lhv_reproduces_werner_born_rule`, `repaired_visibility_exact_bound`, `arbitrary_povm_werner_locality_from_extreme_orbit_lhv` | [CoupledLhv.lean](lean/WernerPovmLhv/CoupledLhv.lean) |

**What resides in Tier 2 (outside the Lean kernel):** The unscreened exact $\mathbb{Z}[\sqrt{5}]$ enumeration of all $922{,}571$ extreme points ($7{,}971$ $I_h$-orbits) of $\mathcal{P}_{Q_{122}}$, $I_{60}$ multiplication closure and $I_h$ vertex-set closure, and the $12{,}000$-state exact $\mathbb{Q}(\sqrt{5})$ evaluation of `alice_122_632.bin` and `bob_122_632_final.bin` are checked by the standalone zero-float Python verifier [verification/verify_werner_povm.py](verification/verify_werner_povm.py). The master Lean theorem `arbitrary_povm_werner_locality_from_extreme_orbit_lhv` takes that finite extreme-point LHV certificate as an explicit hypothesis and formally proves every remaining link to arbitrary finite-outcome qubit POVMs on both sides through $v = 157991/250000$.

## Repository layout

- `paper/`: manuscript (`main.tex`, `main.pdf`), standalone figure generator (`make_figures.py`), and vector figures (`figures/*.pdf`).
- `lean/`: standalone Lean 4.31.0 package (`WernerPovmLhv`), complete 57-theorem axiom audit (`VerifyAxioms.lean`), verification script (`run_lean_verification.sh`), and verbatim replay log (`lean_replay.log`).
- `verification/`: zero-float exact $\mathbb{Q}(\sqrt{5})$ verifier (`verify_werner_povm.py`), exact model and binary certificates (`data/qsqrt5_122vert_model.json`, `data/alice_122_632.bin`, `data/bob_122_632_final.bin`), verbatim replay log (`verify_qsqrt5_replay.log`), and fast integrity checker (`verify_bundle.py`).
- `LICENSE`, `CITATION.cff`, `SHA256SUMS.txt`.

## Citation and rights

Please cite Samuil Petkov, *Bell Locality of Two-Qubit Werner States under Arbitrary General Measurements* (2026); see [CITATION.cff](CITATION.cff).

The author used GPT-6.3 Astra and Gemini Neon 4 (xhigh) during research and preparation of the manuscript. Writing and review combined human and AI contributions.

Code is licensed under the MIT License; manuscript text, figures, and certificate data are licensed under CC BY 4.0. See [LICENSE](LICENSE).
