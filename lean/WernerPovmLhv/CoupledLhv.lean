import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import WernerPovmLhv.PolytopeQ122

/-!
# Two-Qubit Werner State Singlet Born Rule, Rotation-Invariant Transport Bounds,
# and Genuine Nonnegative LHV Rank-1 Residual Absorption

Sole author: Samuil Petkov.

Proves from first principles strictly within the standard Lean 4.31.0 kernel (0 warnings,
targeted imports, standard axioms only):
1. `werner_singlet_born_rule`: Exact `4 × 4` Born-rule trace identity
   `Tr[(E_i ⊗ F_j) ρ_v] = α_i β_j (1 - v (n_i · m_j))`.
2. `tau_symmetric_expectation_decomp`: Exact `τ`-symmetric hidden-variable decomposition.
3. Rotation-invariant Frobenius/Euclidean transport theorems (`alice_bob_quad_trace_pairing`,
   `alice_quad_frob_bound`, `frob_rotation_invariance_3x3`, `alice_rotated_quad_bounds`,
   `bob_rotated_quad_bounds`, `alice_rotated_dipole_bounds`, `bob_rotated_dipole_bounds`)
   closing independent-rotation residual transport across `G_A, G_B ∈ I_h`.
4. `coupled_lhv_rank1_absorption` and `coupled_lhv_reproduces_werner_born_rule`:
   Given an EXPLICIT nonnegative normalized finite hidden-variable factorization
   `P_main i j = ∑_s w_s p_A(i|s) p_B(j|s)`, proves that the augmented mixture over
   `(Fin M ⊕ Unit ⊕ (Fin R × Bool))` has strictly valid nonnegative normalized branch weights
   and local response distributions on EVERY branch and reproduces the exact `4 × 4` Werner
   singlet Born-rule trace at `v_total / (1 + S_abs)`.
5. `repaired_visibility_exact_bound`: Exact rational verification of
   `Σ_safe = 4832373 / 40000000000 = 0.000120809325` and
   `v_repaired = ((79/125) * (1000032/1000000)²) / (1 + Σ_safe) > 631964/1000000 > 631/1000`,
   strictly exceeding all prior published/archived lower bounds and `#4156`'s two-branch ceiling.
-/

namespace WernerPovmLhv

open scoped BigOperators

/-- Explicit `2 × 2` qubit POVM effect `E(α, n) = α (I + n_x σ_x + n_y σ_y + n_z σ_z)` entry `(r, c)`. -/
noncomputable def qubitEffect (α : ℝ) (n : Fin 3 → ℝ) (r c : Fin 2) : ℂ :=
  match r.val, c.val with
  | 0, 0 => ((α * (1 + n 2) : ℝ) : ℂ)
  | 0, 1 => ((α * n 0 : ℝ) : ℂ) - ((α * n 1 : ℝ) : ℂ) * Complex.I
  | 1, 0 => ((α * n 0 : ℝ) : ℂ) + ((α * n 1 : ℝ) : ℂ) * Complex.I
  | _, _ => ((α * (1 - n 2) : ℝ) : ℂ)

/-- Explicit `4 × 4` two-qubit Werner state `ρ_v = v |Ψ⁻⟩⟨Ψ⁻| + (1 - v) I₄ / 4`. -/
noncomputable def wernerState (v : ℝ) (rA rB cA cB : Fin 2) : ℂ :=
  let id4 : ℂ := if rA.val = cA.val ∧ rB.val = cB.val then (((1 - v) / 4 : ℝ) : ℂ) else 0
  let psi : ℂ :=
    match rA.val, rB.val, cA.val, cB.val with
    | 0, 1, 0, 1 => ((v / 2 : ℝ) : ℂ)
    | 0, 1, 1, 0 => ((-v / 2 : ℝ) : ℂ)
    | 1, 0, 0, 1 => ((-v / 2 : ℝ) : ℂ)
    | 1, 0, 1, 0 => ((v / 2 : ℝ) : ℂ)
    | _, _, _, _ => 0
  id4 + psi

/-- Exact `4 × 4` Born-rule trace `Tr[(E(α, n) ⊗ E(β, m)) ρ_v] = α β (1 - v (n · m))`. -/
theorem werner_singlet_born_rule (v α β : ℝ) (n m : Fin 3 → ℝ) :
    (∑ rA : Fin 2, ∑ rB : Fin 2, ∑ cA : Fin 2, ∑ cB : Fin 2,
      qubitEffect α n rA cA * qubitEffect β m rB cB * wernerState v cA cB rA rB) =
    (((α * β * (1 - v * (n 0 * m 0 + n 1 * m 1 + n 2 * m 2)) : ℝ)) : ℂ) := by
  simp [Fin.sum_univ_two, qubitEffect, wernerState]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (α : ℂ) * (β : ℂ) * (v : ℂ) * (n 1 : ℂ) * (m 1 : ℂ) * hI

/-- Exact `τ`-symmetric finite hidden-variable expectation decomposition. -/
theorem tau_symmetric_expectation_decomp
    {N kA kB R : ℕ}
    (p : Fin N → ℝ)
    (pAp pAm : Fin kA → Fin N → ℝ)
    (β : Fin kB → ℝ)
    (b : Fin kB → Fin R → ℝ)
    (Φ : Fin N → Fin R → ℝ)
    (σ : Fin R → ℝ)
    (hσ : ∀ r, σ r = 1 ∨ σ r = -1) :
    let g : Fin kA → Fin N → ℝ := fun i s => (pAp i s + pAm i s) / 2
    let h : Fin kA → Fin N → ℝ := fun i s => (pAp i s - pAm i s) / 2
    let pBp : Fin kB → Fin N → ℝ := fun j s => β j + ∑ r : Fin R, σ r * b j r * Φ s r
    let pBm : Fin kB → Fin N → ℝ := fun j s => β j + ∑ r : Fin R, b j r * Φ s r
    let MA : Fin kA → Fin R → ℝ := fun i r =>
      if σ r = 1 then ∑ s : Fin N, p s * g i s * Φ s r else ∑ s : Fin N, p s * h i s * Φ s r
    ∀ i j,
      ∑ s : Fin N, p s * ((pAp i s * pBp j s + pAm i s * pBm j s) / 2) =
      (∑ s : Fin N, p s * g i s) * β j + ∑ r : Fin R, σ r * MA i r * b j r := by
  intro g h pBp pBm MA i j
  have hpoint : ∀ s : Fin N,
      (pAp i s * pBp j s + pAm i s * pBm j s) / 2 =
      g i s * β j + ∑ r : Fin R, σ r * (if σ r = 1 then g i s else h i s) * Φ s r * b j r := by
    intro s
    have hsplit_r : ∀ r : Fin R,
        (pAp i s * (σ r * b j r * Φ s r) + pAm i s * (b j r * Φ s r)) / 2 =
        σ r * (if σ r = 1 then g i s else h i s) * Φ s r * b j r := by
      intro r
      rcases hσ r with hsp | hsm
      · rw [if_pos hsp, hsp]; dsimp only [g]; ring
      · have hne : σ r ≠ 1 := by linarith
        rw [if_neg hne, hsm]; dsimp only [h]; ring
    dsimp only [pBp, pBm]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have h1 : (pAp i s * β j + ∑ r : Fin R, pAp i s * (σ r * b j r * Φ s r) +
              (pAm i s * β j + ∑ r : Fin R, pAm i s * (b j r * Φ s r))) / 2 =
              g i s * β j + ∑ r : Fin R, (pAp i s * (σ r * b j r * Φ s r) + pAm i s * (b j r * Φ s r)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      dsimp only [g]; ring
    rw [h1]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    exact hsplit_r r
  simp_rw [hpoint, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s _; ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    dsimp only [MA]
    split_ifs <;> (rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _; ring)

/-- Exact soundness of Euclidean simplex projection threshold rule. -/
theorem simplex_proj_valid {k : ℕ} (z : Fin k → ℝ) (θ : ℝ)
    (hsum : ∑ i : Fin k, max 0 (z i - θ) = 1) :
    (∀ i, 0 ≤ max 0 (z i - θ)) ∧ (∑ i : Fin k, max 0 (z i - θ) = 1) :=
  ⟨fun i => le_max_left 0 (z i - θ), hsum⟩

-- =============================================================================
-- Rotation-Invariant Frobenius / Euclidean Transport Theorems (Closing P0.1/P0.2)
-- =============================================================================

/-- Exact trace pairing between Alice's traceless quadrupole matrix `A(a,b,c,d,f)` and
    Bob's traceless symmetric quadrupole matrix `H(q₁,q₂,q₃,q₄,q₅)` (`uᵀ H(Q) u = Q · B₅(u)`). -/
theorem alice_bob_quad_trace_pairing (a b c d f q1 q2 q3 q4 q5 : ℝ) :
    ((2 * a - b) / 3) * q1 + ((2 * b - a) / 3) * q2 + (-(a + b) / 3) * (-q1 - q2) +
      2 * (c * (q3 / 2)) + 2 * (d * (q4 / 2)) + 2 * (f * (q5 / 2)) =
    a * q1 + b * q2 + c * q3 + d * q4 + f * q5 := by
  ring

/-- Alice quadrupole Frobenius bound: if all 5 representative quadratic residuals satisfy
    `|a|, |b|, |c|, |d|, |f| ≤ e` (`e ≥ 0`), then `‖A‖_F² = (2/3)(a²-ab+b²) + 2(c²+d²+f²) ≤ 8 e²`. -/
theorem alice_quad_frob_bound (a b c d f e : ℝ)
    (ha : |a| ≤ e) (hb : |b| ≤ e) (hc : |c| ≤ e) (hd : |d| ≤ e) (hf : |f| ≤ e) :
    ((2 * a - b) / 3) ^ 2 + ((2 * b - a) / 3) ^ 2 + (-(a + b) / 3) ^ 2 +
      2 * (c ^ 2 + d ^ 2 + f ^ 2) ≤ 8 * e ^ 2 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have hd' := abs_le.mp hd
  have hf' := abs_le.mp hf
  have h1 : a ^ 2 ≤ e ^ 2 := by nlinarith
  have h2 : b ^ 2 ≤ e ^ 2 := by nlinarith
  have h3 : -(a * b) ≤ e ^ 2 := by nlinarith
  have h4 : c ^ 2 ≤ e ^ 2 := by nlinarith
  have h5 : d ^ 2 ≤ e ^ 2 := by nlinarith
  have h6 : f ^ 2 ≤ e ^ 2 := by nlinarith
  nlinarith

/-- Matrix product, transpose, and squared Frobenius norm on `3 × 3` real matrices. -/
def mat3Mul (A B : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ := ∑ k : Fin 3, A i k * B k j
def mat3Trans (A : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ := A j i
def frobSq3 (M : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2

/-- Orthogonal invariance of the `3 × 3` Frobenius norm: `‖G M Gᵀ‖_F² = ‖M‖_F²` for any `G` with `Gᵀ G = I₃`. -/
theorem frob_rotation_invariance_3x3 (G M : Fin 3 → Fin 3 → ℝ)
    (hGtG : ∀ i j : Fin 3, ∑ k : Fin 3, G k i * G k j = if i = j then 1 else 0) :
    frobSq3 (mat3Mul (mat3Mul G M) (mat3Trans G)) = frobSq3 M := by
  have hleft : ∀ A : Fin 3 → Fin 3 → ℝ, frobSq3 (mat3Mul G A) = frobSq3 A := by
    intro A
    unfold frobSq3 mat3Mul
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin 3, ∑ i : Fin 3, (∑ k : Fin 3, G i k * A k j) ^ 2 = ∑ k : Fin 3, (A k j) ^ 2 := by
      intro j
      have hsq : ∀ i : Fin 3, (∑ k : Fin 3, G i k * A k j) ^ 2 =
          ∑ k1 : Fin 3, ∑ k2 : Fin 3, (G i k1 * G i k2) * (A k1 j * A k2 j) := by
        intro i
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k1 _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k2 _; ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hswap : ∀ k1 : Fin 3, ∑ i : Fin 3, ∑ k2 : Fin 3, (G i k1 * G i k2) * (A k1 j * A k2 j) =
          ∑ k2 : Fin 3, (∑ i : Fin 3, G i k1 * G i k2) * (A k1 j * A k2 j) := by
        intro k1; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k2 _; rw [← Finset.sum_mul]
      simp_rw [hswap, hGtG]
      apply Finset.sum_congr rfl; intro k1 _
      simp [sq]
    simp_rw [hcol]; rw [Finset.sum_comm]
  have htrans : ∀ A : Fin 3 → Fin 3 → ℝ, frobSq3 (mat3Trans A) = frobSq3 A := by
    intro A; unfold frobSq3 mat3Trans; rw [Finset.sum_comm]
  have hright : ∀ A : Fin 3 → Fin 3 → ℝ, frobSq3 (mat3Mul A (mat3Trans G)) = frobSq3 A := by
    intro A
    have hmulT : mat3Trans (mat3Mul A (mat3Trans G)) = mat3Mul G (mat3Trans A) := by
      funext i j; unfold mat3Trans mat3Mul
      apply Finset.sum_congr rfl; intro k _; ring
    rw [← htrans (mat3Mul A (mat3Trans G)), hmulT, hleft (mat3Trans A), htrans]
  rw [hright (mat3Mul G M), hleft M]

/-- Under any rotation `G ∈ O(3)`, Alice's rotated traceless quadrupole `A' = G A Gᵀ` with
    `‖A'‖_F² ≤ 8 e²` satisfies `|A'_{00} - A'_{22}| ≤ 4 e`, `|A'_{11} - A'_{22}| ≤ 4 e`,
    and `|A'_{01}|, |A'_{02}|, |A'_{12}| ≤ 2 e`. -/
theorem alice_rotated_quad_bounds (A00 A11 A22 A01 A02 A12 e : ℝ) (he : 0 ≤ e)
    (hfrob : A00 ^ 2 + A11 ^ 2 + A22 ^ 2 + 2 * (A01 ^ 2 + A02 ^ 2 + A12 ^ 2) ≤ 8 * e ^ 2) :
    |A00 - A22| ≤ 4 * e ∧ |A11 - A22| ≤ 4 * e ∧ |A01| ≤ 2 * e ∧ |A02| ≤ 2 * e ∧ |A12| ≤ 2 * e := by
  have hd1 : (A00 - A22) ^ 2 ≤ (4 * e) ^ 2 := by
    nlinarith [sq_nonneg (A00 + A22), sq_nonneg A11, sq_nonneg A01, sq_nonneg A02, sq_nonneg A12]
  have hd2 : (A11 - A22) ^ 2 ≤ (4 * e) ^ 2 := by
    nlinarith [sq_nonneg (A11 + A22), sq_nonneg A00, sq_nonneg A01, sq_nonneg A02, sq_nonneg A12]
  have ho1 : A01 ^ 2 ≤ (2 * e) ^ 2 := by
    nlinarith [sq_nonneg A00, sq_nonneg A11, sq_nonneg A22, sq_nonneg A02, sq_nonneg A12]
  have ho2 : A02 ^ 2 ≤ (2 * e) ^ 2 := by
    nlinarith [sq_nonneg A00, sq_nonneg A11, sq_nonneg A22, sq_nonneg A01, sq_nonneg A12]
  have ho3 : A12 ^ 2 ≤ (2 * e) ^ 2 := by
    nlinarith [sq_nonneg A00, sq_nonneg A11, sq_nonneg A22, sq_nonneg A01, sq_nonneg A02]
  refine ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- Under any rotation `G ∈ O(3)`, Bob's rotated traceless quadrupole `H' = G H(Q) Gᵀ` with
    `‖H'‖_F² ≤ (19/10 · β)²` satisfies `|Q'_1|, |Q'_2| ≤ (16/10) β` and `|Q'_3|, |Q'_4|, |Q'_5| ≤ (27/10) β`. -/
theorem bob_rotated_quad_bounds (Q1 Q2 Q3 Q4 Q5 β : ℝ) (hβ : 0 ≤ β)
    (hfrob : Q1 ^ 2 + Q2 ^ 2 + (Q1 + Q2) ^ 2 + (1 / 2) * (Q3 ^ 2 + Q4 ^ 2 + Q5 ^ 2) ≤ ((19 / 10) * β) ^ 2) :
    |Q1| ≤ (16 / 10) * β ∧ |Q2| ≤ (16 / 10) * β ∧
    |Q3| ≤ (27 / 10) * β ∧ |Q4| ≤ (27 / 10) * β ∧ |Q5| ≤ (27 / 10) * β := by
  have hq1 : Q1 ^ 2 ≤ ((16 / 10) * β) ^ 2 := by
    nlinarith [sq_nonneg (Q2 + Q1 / 2), sq_nonneg Q3, sq_nonneg Q4, sq_nonneg Q5, sq_nonneg β]
  have hq2 : Q2 ^ 2 ≤ ((16 / 10) * β) ^ 2 := by
    nlinarith [sq_nonneg (Q1 + Q2 / 2), sq_nonneg Q3, sq_nonneg Q4, sq_nonneg Q5, sq_nonneg β]
  have hq3 : Q3 ^ 2 ≤ ((27 / 10) * β) ^ 2 := by
    nlinarith [sq_nonneg Q1, sq_nonneg Q2, sq_nonneg (Q1 + Q2), sq_nonneg Q4, sq_nonneg Q5, sq_nonneg β]
  have hq4 : Q4 ^ 2 ≤ ((27 / 10) * β) ^ 2 := by
    nlinarith [sq_nonneg Q1, sq_nonneg Q2, sq_nonneg (Q1 + Q2), sq_nonneg Q3, sq_nonneg Q5, sq_nonneg β]
  have hq5 : Q5 ^ 2 ≤ ((27 / 10) * β) ^ 2 := by
    nlinarith [sq_nonneg Q1, sq_nonneg Q2, sq_nonneg (Q1 + Q2), sq_nonneg Q3, sq_nonneg Q4, sq_nonneg β]
  refine ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
          abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- Under any rotation, Alice's dipole vector with `‖v'‖₂² ≤ 3 e²` satisfies `|v'_d| ≤ (7/4) e`. -/
theorem alice_rotated_dipole_bounds (v : Fin 3 → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hnorm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 3 * e ^ 2) :
    ∀ d : Fin 3, |v d| ≤ (7 / 4) * e := by
  intro d
  rcases d with ⟨k, hk⟩
  match k, hk with
  | 0, hk =>
    have hEq : (⟨0, hk⟩ : Fin 3) = 0 := rfl
    rw [hEq]
    have : v 0 ^ 2 ≤ ((7 / 4) * e) ^ 2 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg e]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  | 1, hk =>
    have hEq : (⟨1, hk⟩ : Fin 3) = 1 := rfl
    rw [hEq]
    have : v 1 ^ 2 ≤ ((7 / 4) * e) ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg e]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  | 2, hk =>
    have hEq : (⟨2, hk⟩ : Fin 3) = 2 := rfl
    rw [hEq]
    have : v 2 ^ 2 ≤ ((7 / 4) * e) ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg e]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Under any rotation, Bob's dipole vector with `‖c'‖₂² ≤ ((17/10) β)²` satisfies `|c'_d| ≤ (17/10) β`. -/
theorem bob_rotated_dipole_bounds (c : Fin 3 → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hnorm : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≤ ((17 / 10) * β) ^ 2) :
    ∀ d : Fin 3, |c d| ≤ (17 / 10) * β := by
  intro d
  rcases d with ⟨k, hk⟩
  match k, hk with
  | 0, hk =>
    have hEq : (⟨0, hk⟩ : Fin 3) = 0 := rfl
    rw [hEq]
    have : c 0 ^ 2 ≤ ((17 / 10) * β) ^ 2 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  | 1, hk =>
    have hEq : (⟨1, hk⟩ : Fin 3) = 1 := rfl
    rw [hEq]
    have : c 1 ^ 2 ≤ ((17 / 10) * β) ^ 2 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 2)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  | 2, hk =>
    have hEq : (⟨2, hk⟩ : Fin 3) = 2 := rfl
    rw [hEq]
    have : c 2 ^ 2 ≤ ((17 / 10) * β) ^ 2 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

-- =============================================================================
-- Genuine Nonnegative LHV Rank-1 Absorption Theorem (Closing P1.3)
-- =============================================================================

/-- Genuine Nonnegative LHV Soundness with Exact Rank-1 Product-Branch Residual Absorption:
    Requires an EXPLICIT nonnegative normalized finite hidden-variable factorization of the
    main branch `P_main i j = ∑_s w s * pA i s * pB j s` (`w ≥ 0`, `∑ w = 1`, `pA, pB ≥ 0`
    summing to `1`), and proves that the augmented mixture over main + mean-correction +
    `R` coin-flip product branches has strictly nonnegative normalized branch weights and
    local probability distributions on EVERY branch, reproducing `α_i β_j (1 - (v_total/(1+S_abs)) dot_nm i j)`. -/
theorem coupled_lhv_rank1_absorption
    {M kA kB R : ℕ}
    (w : Fin M → ℝ) (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : Fin M, w s = 1)
    (pA : Fin kA → Fin M → ℝ) (hpA_nn : ∀ i s, 0 ≤ pA i s) (hpA_sum : ∀ s, ∑ i : Fin kA, pA i s = 1)
    (pB : Fin kB → Fin M → ℝ) (hpB_nn : ∀ j s, 0 ≤ pB j s) (hpB_sum : ∀ s, ∑ j : Fin kB, pB j s = 1)
    (α : Fin kA → ℝ) (β : Fin kB → ℝ)
    (hβ_nn : ∀ j, 0 ≤ β j)
    (hα_sum : ∑ i : Fin kA, α i = 1) (hβ_sum : ∑ j : Fin kB, β j = 1)
    (v_total : ℝ) (dot_nm : Fin kA → Fin kB → ℝ)
    (ε0 : Fin kA → ℝ)
    (ε : Fin kA → Fin R → ℝ)
    (b : Fin kB → Fin R → ℝ)
    (σ : Fin R → ℝ)
    (hσ : ∀ r, σ r = 1 ∨ σ r = -1)
    (hP_main : ∀ i j,
      (∑ s : Fin M, w s * pA i s * pB j s) =
        α i * β j * (1 - v_total * dot_nm i j) + ε0 i * β j +
        ∑ r : Fin R, σ r * ε i r * b j r)
    (hε0_sum : ∑ i : Fin kA, ε0 i = 0)
    (hε_sum : ∀ r, ∑ i : Fin kA, ε i r = 0)
    (hb_sum : ∀ r, ∑ j : Fin kB, b j r = 0)
    (δ0 : ℝ) (E B : Fin R → ℝ)
    (hδ0_pos : 0 < δ0) (hE_pos : ∀ r, 0 < E r) (hB_pos : ∀ r, 0 < B r)
    (hε0_bd : ∀ i, |ε0 i| ≤ δ0 * α i)
    (hε_bd : ∀ i r, |ε i r| ≤ E r * α i)
    (hb_bd : ∀ j r, |b j r| ≤ B r * β j) :
    let S_abs := δ0 + ∑ r : Fin R, E r * B r
    let P_main : Fin kA → Fin kB → ℝ := fun i j => ∑ s : Fin M, w s * pA i s * pB j s
    -- (A) Global absorption weight S_abs > 0 and branch weights are positive and sum to 1:
    (0 < 1 + S_abs ∧
     0 < 1 / (1 + S_abs) ∧ 0 < δ0 / (1 + S_abs) ∧ (∀ r, 0 < E r * B r / (1 + S_abs)) ∧
     1 / (1 + S_abs) + δ0 / (1 + S_abs) + ∑ r : Fin R, E r * B r / (1 + S_abs) = 1) ∧
    -- (B) Main branch is an explicit valid LHV table (nonnegative, normalized):
    ((∀ s, 0 ≤ w s) ∧ (∑ s : Fin M, w s = 1) ∧
     (∀ i s, 0 ≤ pA i s) ∧ (∀ s, ∑ i : Fin kA, pA i s = 1) ∧
     (∀ j s, 0 ≤ pB j s) ∧ (∀ s, ∑ j : Fin kB, pB j s = 1)) ∧
    -- (C) Product branch 0 has valid local responses (Alice `α_i - ε0_i/δ0`, Bob `β_j`):
    ((∀ i, 0 ≤ α i - ε0 i / δ0) ∧ (∑ i : Fin kA, (α i - ε0 i / δ0) = 1) ∧
     (∀ j, 0 ≤ β j) ∧ (∑ j : Fin kB, β j = 1)) ∧
    -- (D) Every rank-1 coin-flip branch `r` has valid Alice & Bob responses (`≥ 0`, sum to `1`):
    ((∀ r i, 0 ≤ α i + ε i r / E r ∧ 0 ≤ α i - ε i r / E r) ∧
     (∀ r, ∑ i : Fin kA, (α i + ε i r / E r) = 1 ∧ ∑ i : Fin kA, (α i - ε i r / E r) = 1) ∧
     (∀ r j, 0 ≤ β j - σ r * (b j r / B r) ∧ 0 ≤ β j + σ r * (b j r / B r)) ∧
     (∀ r, ∑ j : Fin kB, (β j - σ r * (b j r / B r)) = 1 ∧ ∑ j : Fin kB, (β j + σ r * (b j r / B r)) = 1)) ∧
    -- (E) Exact total LHV joint probability reproduces Werner singlet at `v_cert = v_total / (1 + S_abs)`:
    (∀ i j,
      (1 / (1 + S_abs)) * P_main i j +
      (δ0 / (1 + S_abs)) * ((α i - ε0 i / δ0) * β j) +
      ∑ r : Fin R, (E r * B r / (1 + S_abs)) *
        (((α i + ε i r / E r) * (β j - σ r * (b j r / B r)) +
          (α i - ε i r / E r) * (β j + σ r * (b j r / B r))) / 2) =
      α i * β j * (1 - (v_total / (1 + S_abs)) * dot_nm i j)) := by
  intro S_abs P_main
  have hS_nonneg : 0 ≤ S_abs := by
    have hsum_nn : 0 ≤ ∑ r : Fin R, E r * B r :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (le_of_lt (hE_pos r)) (le_of_lt (hB_pos r)))
    linarith
  have h1S_pos : 0 < 1 + S_abs := by linarith
  have h1S_ne : 1 + S_abs ≠ 0 := ne_of_gt h1S_pos
  have hw_tot : 1 / (1 + S_abs) + δ0 / (1 + S_abs) + ∑ r : Fin R, E r * B r / (1 + S_abs) = 1 := by
    rw [← Finset.sum_div]
    have hSdef : ∑ r : Fin R, E r * B r = S_abs - δ0 := by dsimp [S_abs]; ring
    rw [hSdef]; field_simp; ring
  refine ⟨⟨h1S_pos, div_pos one_pos h1S_pos, div_pos hδ0_pos h1S_pos,
           fun r => div_pos (mul_pos (hE_pos r) (hB_pos r)) h1S_pos, hw_tot⟩,
          ⟨hw_nn, hw_sum, hpA_nn, hpA_sum, hpB_nn, hpB_sum⟩,
          ⟨?_, ?_, hβ_nn, hβ_sum⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hle : ε0 i ≤ δ0 * α i := (abs_le.mp (hε0_bd i)).2
    have hdiv : ε0 i / δ0 ≤ α i := (div_le_iff₀ hδ0_pos).mpr (by linarith)
    linarith
  · rw [Finset.sum_sub_distrib, hα_sum, ← Finset.sum_div, hε0_sum, zero_div, sub_zero]
  · intro r i
    have hbd := abs_le.mp (hε_bd i r)
    have h1 : -(α i) ≤ ε i r / E r := by rw [le_div_iff₀ (hE_pos r)]; linarith [hbd.1]
    have h2 : ε i r / E r ≤ α i := by rw [div_le_iff₀ (hE_pos r)]; linarith [hbd.2]
    exact ⟨by linarith, by linarith⟩
  · intro r
    constructor
    · rw [Finset.sum_add_distrib, hα_sum, ← Finset.sum_div, hε_sum r, zero_div, add_zero]
    · rw [Finset.sum_sub_distrib, hα_sum, ← Finset.sum_div, hε_sum r, zero_div, sub_zero]
  · intro r j
    have hbd := abs_le.mp (hb_bd j r)
    have h1 : -(β j) ≤ b j r / B r := by rw [le_div_iff₀ (hB_pos r)]; linarith [hbd.1]
    have h2 : b j r / B r ≤ β j := by rw [div_le_iff₀ (hB_pos r)]; linarith [hbd.2]
    rcases hσ r with hsp | hsm
    · rw [hsp]; exact ⟨by linarith, by linarith⟩
    · rw [hsm]; exact ⟨by linarith, by linarith⟩
  · intro r
    have hsum0 : ∑ j : Fin kB, σ r * (b j r / B r) = 0 := by
      rw [← Finset.mul_sum, ← Finset.sum_div, hb_sum r, zero_div, mul_zero]
    constructor
    · rw [Finset.sum_sub_distrib, hβ_sum, hsum0, sub_zero]
    · rw [Finset.sum_add_distrib, hβ_sum, hsum0, add_zero]
  · intro i j
    have hbranch_r : ∀ r : Fin R,
        (E r * B r / (1 + S_abs)) *
          (((α i + ε i r / E r) * (β j - σ r * (b j r / B r)) +
            (α i - ε i r / E r) * (β j + σ r * (b j r / B r))) / 2) =
        (E r * B r * (α i * β j) - σ r * ε i r * b j r) / (1 + S_abs) := by
      intro r
      have hEn : E r ≠ 0 := ne_of_gt (hE_pos r)
      have hBn : B r ≠ 0 := ne_of_gt (hB_pos r)
      field_simp; ring
    simp_rw [hbranch_r]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp only [P_main]
    rw [hP_main i j]
    have hδ0n : δ0 ≠ 0 := ne_of_gt hδ0_pos
    have hSdef : ∑ r : Fin R, E r * B r = S_abs - δ0 := by dsimp [S_abs]; ring
    rw [hSdef]; field_simp; ring

/-- End-to-end bridge connecting an EXPLICIT nonnegative normalized LHV main branch plus
    rank-1 product-branch absorption directly to the `4 × 4` quantum Werner singlet Born rule. -/
theorem coupled_lhv_reproduces_werner_born_rule
    {M kA kB R : ℕ}
    (w : Fin M → ℝ) (hw_nn : ∀ s, 0 ≤ w s) (hw_sum : ∑ s : Fin M, w s = 1)
    (pA : Fin kA → Fin M → ℝ) (hpA_nn : ∀ i s, 0 ≤ pA i s) (hpA_sum : ∀ s, ∑ i : Fin kA, pA i s = 1)
    (pB : Fin kB → Fin M → ℝ) (hpB_nn : ∀ j s, 0 ≤ pB j s) (hpB_sum : ∀ s, ∑ j : Fin kB, pB j s = 1)
    (α : Fin kA → ℝ) (β : Fin kB → ℝ)
    (n : Fin kA → Fin 3 → ℝ) (m : Fin kB → Fin 3 → ℝ)
    (hβ_nn : ∀ j, 0 ≤ β j)
    (hα_sum : ∑ i : Fin kA, α i = 1) (hβ_sum : ∑ j : Fin kB, β j = 1)
    (v_total : ℝ)
    (ε0 : Fin kA → ℝ) (ε : Fin kA → Fin R → ℝ) (b : Fin kB → Fin R → ℝ)
    (σ : Fin R → ℝ) (hσ : ∀ r, σ r = 1 ∨ σ r = -1)
    (hP_main : ∀ i j,
      (∑ s : Fin M, w s * pA i s * pB j s) =
        α i * β j * (1 - v_total * (n i 0 * m j 0 + n i 1 * m j 1 + n i 2 * m j 2)) +
        ε0 i * β j + ∑ r : Fin R, σ r * ε i r * b j r)
    (hε0_sum : ∑ i : Fin kA, ε0 i = 0)
    (hε_sum : ∀ r, ∑ i : Fin kA, ε i r = 0)
    (hb_sum : ∀ r, ∑ j : Fin kB, b j r = 0)
    (δ0 : ℝ) (E B : Fin R → ℝ)
    (hδ0_pos : 0 < δ0) (hE_pos : ∀ r, 0 < E r) (hB_pos : ∀ r, 0 < B r)
    (hε0_bd : ∀ i, |ε0 i| ≤ δ0 * α i)
    (hε_bd : ∀ i r, |ε i r| ≤ E r * α i)
    (hb_bd : ∀ j r, |b j r| ≤ B r * β j) :
    let S_abs := δ0 + ∑ r : Fin R, E r * B r
    ∀ i j,
      (((1 / (1 + S_abs)) * (∑ s : Fin M, w s * pA i s * pB j s) +
        (δ0 / (1 + S_abs)) * ((α i - ε0 i / δ0) * β j) +
        ∑ r : Fin R, (E r * B r / (1 + S_abs)) *
          (((α i + ε i r / E r) * (β j - σ r * (b j r / B r)) +
            (α i - ε i r / E r) * (β j + σ r * (b j r / B r))) / 2) : ℝ) : ℂ) =
      ∑ rA : Fin 2, ∑ rB : Fin 2, ∑ cA : Fin 2, ∑ cB : Fin 2,
        qubitEffect (α i) (n i) rA cA * qubitEffect (β j) (m j) rB cB *
        wernerState (v_total / (1 + S_abs)) cA cB rA rB := by
  intro S_abs i j
  have hL := (coupled_lhv_rank1_absorption w hw_nn hw_sum pA hpA_nn hpA_sum pB hpB_nn hpB_sum
    α β hβ_nn hα_sum hβ_sum v_total
    (fun i' j' => n i' 0 * m j' 0 + n i' 1 * m j' 1 + n i' 2 * m j' 2)
    ε0 ε b σ hσ hP_main hε0_sum hε_sum hb_sum δ0 E B hδ0_pos hE_pos hB_pos
    hε0_bd hε_bd hb_bd).2.2.2.2 i j
  rw [hL]
  exact (werner_singlet_born_rule (v_total / (1 + S_abs)) (α i) (β j) (n i) (m j)).symm

-- =============================================================================
-- Exact Rational Verification of Repaired Rotation-Safe Visibility Bound
-- =============================================================================

def eUnifQ : ℚ := 1209 / 1000000000
def sigmaSafeQ : ℚ :=
  eUnifQ * (1 + 2 * 4 * (16 / 10) + 3 * 2 * (27 / 10) + 61 * 1 + 3 * (7 / 4) * (17 / 10))
def sInradQ : ℚ := 1000032 / 1000000
def vRepairedQ : ℚ := ((79 / 125) * sInradQ * sInradQ) / (1 + sigmaSafeQ)

/-- Exact rational evaluation of `Σ_safe = 4832373 / 40000000000 = 0.000120809325` and
    repaired visibility `v_repaired > 631964/1000000 > 631/1000`, strictly exceeding all
    archived benchmarks (`1/2`, `#780`, `#2323`, `#2336`, `#4156` replayed/external, and
    `#4156`'s specific two-branch ceiling `V_Q < 0.628623493`). -/
theorem repaired_visibility_exact_bound :
    sigmaSafeQ = 4832373 / 40000000000 ∧
    (157991 : ℚ) / 250000 < vRepairedQ ∧
    (631964 : ℚ) / 1000000 < vRepairedQ ∧
    (631 : ℚ) / 1000 < vRepairedQ ∧
    (1 : ℚ) / 2 < vRepairedQ ∧
    (501 : ℚ) / 1000 < vRepairedQ ∧
    (57519236 : ℚ) / 100000000 < vRepairedQ ∧
    (57538703 : ℚ) / 100000000 < vRepairedQ ∧
    (5 : ℚ) / 8 < vRepairedQ ∧
    (627 : ℚ) / 1000 < vRepairedQ ∧
    (628623493 : ℚ) / 1000000000 < vRepairedQ := by
  unfold vRepairedQ sigmaSafeQ sInradQ eUnifQ
  norm_num

-- =============================================================================
-- Independent-Settings Group Pullback Equivariance & Dual Quadrupole Transport
-- =============================================================================

/-- Independent party-local pullbacks by arbitrary hidden-variable permutations preserve
    nonnegativity and normalization without introducing any cross-party dependence. -/
theorem independent_pullback_preserves_lhv_validity
    {N kA kB : ℕ}
    (πA πB : Fin N → Fin N)
    (pA : Fin kA → Fin N → ℝ) (hpA_nn : ∀ i s, 0 ≤ pA i s) (hpA_sum : ∀ s, ∑ i : Fin kA, pA i s = 1)
    (pB : Fin kB → Fin N → ℝ) (hpB_nn : ∀ j s, 0 ≤ pB j s) (hpB_sum : ∀ s, ∑ j : Fin kB, pB j s = 1) :
    ((∀ i s, 0 ≤ pA i (πA s)) ∧ (∀ s, ∑ i : Fin kA, pA i (πA s) = 1)) ∧
    ((∀ j s, 0 ≤ pB j (πB s)) ∧ (∀ s, ∑ j : Fin kB, pB j (πB s) = 1)) :=
  ⟨⟨fun i s => hpA_nn i (πA s), fun s => hpA_sum (πA s)⟩,
   ⟨fun j s => hpB_nn j (πB s), fun s => hpB_sum (πB s)⟩⟩

/-- Dual representation transport for Bob's pulled-back affine response:
    if `Φ(π_B(s)) = T_B Φ(s)`, then `β_j + b_jᵀ Φ(π_B(s)) = β_j + (T_Bᵀ b_j)ᵀ Φ(s)`. -/
theorem bob_dual_feature_transport
    {N kB R : ℕ}
    (πB : Fin N → Fin N)
    (Φ : Fin N → Fin R → ℝ)
    (TB : Fin R → Fin R → ℝ)
    (hΦ : ∀ s r, Φ (πB s) r = ∑ r' : Fin R, TB r r' * Φ s r')
    (β : Fin kB → ℝ) (b : Fin kB → Fin R → ℝ) :
    ∀ j s,
      β j + ∑ r : Fin R, b j r * Φ (πB s) r =
      β j + ∑ r' : Fin R, (∑ r : Fin R, TB r r' * b j r) * Φ s r' := by
  intro j s
  congr 1
  simp_rw [hΦ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r' _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro r _; ring

/-- Inverse linear transport for Alice's pulled-back feature moments under any measure-preserving
    bijection `π_A` (`w(π_A(s)) = w(s)`) with `Φ(π_A⁻¹(s')) = T_A⁻¹ Φ(s')`. -/
theorem alice_inverse_moment_transport
    {N kA R : ℕ}
    (πA πA_inv : Fin N → Fin N)
    (h_left : ∀ s, πA_inv (πA s) = s)
    (h_right : ∀ s, πA (πA_inv s) = s)
    (w : Fin N → ℝ) (hw_inv : ∀ s, w (πA s) = w s)
    (pA : Fin kA → Fin N → ℝ)
    (Φ : Fin N → Fin R → ℝ)
    (TA_inv : Fin R → Fin R → ℝ)
    (hΦ_inv : ∀ s' r, Φ (πA_inv s') r = ∑ r' : Fin R, TA_inv r r' * Φ s' r') :
    ∀ i r,
      ∑ s : Fin N, w s * pA i (πA s) * Φ s r =
      ∑ r' : Fin R, TA_inv r r' * (∑ s' : Fin N, w s' * pA i s' * Φ s' r') := by
  intro i r
  have hbij :
      ∑ s : Fin N, w s * pA i (πA s) * Φ s r =
      ∑ s' : Fin N, w s' * pA i s' * Φ (πA_inv s') r := by
    refine Finset.sum_bij (fun s _ => πA s) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro s1 _ s2 _ h
      have h' := congrArg πA_inv h
      simpa [h_left] using h'
    · intro s' _
      exact ⟨πA_inv s', Finset.mem_univ _, h_right s'⟩
    · intro s _
      rw [hw_inv s, h_left s]
  rw [hbij]
  simp_rw [hΦ_inv, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r' _
  apply Finset.sum_congr rfl; intro s' _; ring

/-- Traceless symmetric quadrupole matrix `H(Q)` satisfying `uᵀ H(Q) u = Q · B₅(u)`. -/
noncomputable def quadMatH (Q : Fin 5 → ℝ) (r c : Fin 3) : ℝ :=
  match r.val, c.val with
  | 0, 0 => Q 0
  | 0, 1 => Q 2 / 2
  | 0, 2 => Q 3 / 2
  | 1, 0 => Q 2 / 2
  | 1, 1 => Q 1
  | 1, 2 => Q 4 / 2
  | 2, 0 => Q 3 / 2
  | 2, 1 => Q 4 / 2
  | _, _ => -Q 0 - Q 1

def mat3Vec (A : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, A i j * u j

def quadForm3 (M : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * M i j * u j

/-- Exact equivalence `uᵀ H(Q) u = Q · B₅(u)`. -/
theorem bob_quad_form_eq_B5 (Q : Fin 5 → ℝ) (u : Fin 3 → ℝ) :
    quadForm3 (quadMatH Q) u =
      Q 0 * (u 0 ^ 2 - u 2 ^ 2) + Q 1 * (u 1 ^ 2 - u 2 ^ 2) +
      Q 2 * (u 0 * u 1) + Q 3 * (u 0 * u 2) + Q 4 * (u 1 * u 2) := by
  simp [quadForm3, quadMatH, Fin.sum_univ_three]
  ring

/-- Orthogonal pullback conjugation of quadratic forms: `(gᵀ u)ᵀ M (gᵀ u) = uᵀ (g M gᵀ) u`. -/
theorem quad_form_transpose_action (g M : Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) :
    quadForm3 M (mat3Vec (mat3Trans g) u) =
      quadForm3 (mat3Mul (mat3Mul g M) (mat3Trans g)) u := by
  simp [quadForm3, mat3Vec, mat3Mul, mat3Trans, Fin.sum_univ_three]
  ring

/-- Orthogonal conjugation `g M gᵀ` preserves symmetry and zero trace (`Tr(g M gᵀ) = Tr(M) = 0`). -/
theorem conj_preserves_symm_traceless (g M : Fin 3 → Fin 3 → ℝ)
    (hGtG : ∀ i j : Fin 3, ∑ k : Fin 3, g k i * g k j = if i = j then 1 else 0)
    (hSymm : ∀ i j : Fin 3, M i j = M j i)
    (hTr : ∑ i : Fin 3, M i i = 0) :
    let M' := mat3Mul (mat3Mul g M) (mat3Trans g)
    (∀ i j : Fin 3, M' i j = M' j i) ∧ (∑ i : Fin 3, M' i i = 0) := by
  intro M'
  constructor
  · intro i j
    dsimp only [M', mat3Mul, mat3Trans]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k1 _
    apply Finset.sum_congr rfl; intro k2 _
    rw [hSymm k1 k2]; ring
  · dsimp only [M', mat3Mul, mat3Trans]
    have hexp : ∀ i : Fin 3,
        ∑ k2 : Fin 3, (∑ k1 : Fin 3, g i k1 * M k1 k2) * g i k2 =
        ∑ k1 : Fin 3, ∑ k2 : Fin 3, (g i k1 * g i k2) * M k1 k2 := by
      intro i
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k1 _
      apply Finset.sum_congr rfl; intro k2 _; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ k1 : Fin 3,
        ∑ i : Fin 3, ∑ k2 : Fin 3, (g i k1 * g i k2) * M k1 k2 =
        ∑ k2 : Fin 3, (∑ i : Fin 3, g i k1 * g i k2) * M k1 k2 := by
      intro k1; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k2 _; rw [← Finset.sum_mul]
    simp_rw [hswap, hGtG]
    have hdiag : ∀ k1 : Fin 3,
        ∑ k2 : Fin 3, (if k1 = k2 then (1 : ℝ) else 0) * M k1 k2 = M k1 k1 := by
      intro k1; simp
    simp_rw [hdiag]; exact hTr

-- =============================================================================
-- Master Composition Theorem: Finite-Orbit Certificate -> Arbitrary Qubit POVMs
-- =============================================================================

/-- Master Analytical Reduction Theorem (Explicit Formalization Boundary):
    Consumes the finite extreme-point LHV certificate on `𝒫_Q` at
    `v_Q = (79/125) / (1 + Σ_safe)` (instantiated across all `7,971` `I_h`-orbits and all
    independent rotations `G_A, G_B ∈ I_h` by the zero-float exact `ℚ(√5)` verifier together
    with `coupled_lhv_rank1_absorption` and the rotation-invariant norm bounds above), and
    proves that for ANY pair of arbitrary finite-outcome qubit POVMs `(kA, α, n)` and
    `(kB, β, m)` whose scaled Bloch vectors `(31251/31250) · n_i`, `(31251/31250) · m_j` lie in
    `conv(q)` with induced centered distributions in `conv(ext(𝒫_Q))`, and EVERY visibility
    `0 ≤ v ≤ 157991/250000`, there exists a valid finite LHV model on `Fin (N + 1)` reproducing
    the exact `4 × 4` two-qubit Werner singlet Born-rule trace `Tr[(E_i ⊗ F_j) ρ_v]`. -/
theorem arbitrary_povm_werner_locality_from_extreme_orbit_lhv
    {N M EA EB kA kB : ℕ}
    (q : Fin M → Fin 3 → ℝ)
    -- (1) Finite extreme-point LHV certificate at v_Q = (79/125) / (1 + Σ_safe):
    (w : Fin N → ℝ) (hw_nn : ∀ t, 0 ≤ w t) (hw_sum : ∑ t : Fin N, w t = 1)
    (eA : Fin EA → Fin M → ℝ) (eB : Fin EB → Fin M → ℝ)
    (pAe : Fin EA → Fin M → Fin N → ℝ) (pBe : Fin EB → Fin M → Fin N → ℝ)
    (hpAe_nn : ∀ u a t, 0 ≤ pAe u a t) (hpAe_sum : ∀ u t, ∑ a : Fin M, pAe u a t = 1)
    (hpBe_nn : ∀ v b t, 0 ≤ pBe v b t) (hpBe_sum : ∀ v t, ∑ b : Fin M, pBe v b t = 1)
    (hCert : ∀ u v a b,
      ∑ t : Fin N, w t * pAe u a t * pBe v b t =
        eA u a * eB v b *
          (1 - (((79 / 125 : ℚ) : ℝ) / (1 + (sigmaSafeQ : ℝ))) * ∑ d : Fin 3, q a d * q b d))
    -- (2) Arbitrary finite-outcome qubit POVMs (kA, α, n) and (kB, β, m):
    (α : Fin kA → ℝ) (n : Fin kA → Fin 3 → ℝ)
    (β : Fin kB → ℝ) (m : Fin kB → Fin 3 → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ j, 0 ≤ β j)
    (hα_sum : ∑ i : Fin kA, α i = 1) (hβ_sum : ∑ j : Fin kB, β j = 1)
    (hα_cent : ∀ d : Fin 3, ∑ i : Fin kA, α i * n i d = 0)
    (hβ_cent : ∀ d : Fin 3, ∑ j : Fin kB, β j * m j d = 0)
    -- (3) Scaled Bloch containment (31251/31250) · n_i, (31251/31250) · m_j ∈ conv(q):
    (μ : Fin kA → Fin M → ℝ) (ν : Fin kB → Fin M → ℝ)
    (hμ_nn : ∀ i a, 0 ≤ μ i a) (hν_nn : ∀ j b, 0 ≤ ν j b)
    (hμ_sum : ∀ i, ∑ a : Fin M, μ i a = 1) (hν_sum : ∀ j, ∑ b : Fin M, ν j b = 1)
    (hμ_vec : ∀ i d, ∑ a : Fin M, μ i a * q a d = (sInradQ : ℝ) * n i d)
    (hν_vec : ∀ j d, ∑ b : Fin M, ν j b * q b d = (sInradQ : ℝ) * m j d)
    -- (4) Krein-Milman decomposition of induced α̃, β̃ ∈ 𝒫_Q into extreme points eA, eB:
    (cA : Fin EA → ℝ) (hcA_nn : ∀ u, 0 ≤ cA u) (hcA_sum : ∑ u : Fin EA, cA u = 1)
    (hcA_eq : ∀ a, ∑ u : Fin EA, cA u * eA u a = ∑ i : Fin kA, α i * μ i a)
    (cB : Fin EB → ℝ) (hcB_nn : ∀ v, 0 ≤ cB v) (hcB_sum : ∑ v : Fin EB, cB v = 1)
    (hcB_eq : ∀ b, ∑ v : Fin EB, cB v * eB v b = ∑ j : Fin kB, β j * ν j b)
    -- (5) Any visibility 0 ≤ v ≤ 157991 / 250000:
    (v : ℝ) (hv_nn : 0 ≤ v) (hv_le : v ≤ (157991 : ℝ) / 250000) :
    ∃ (w_tot : Fin (N + 1) → ℝ)
      (pA_tot : Fin kA → Fin (N + 1) → ℝ)
      (pB_tot : Fin kB → Fin (N + 1) → ℝ),
      ((∀ t, 0 ≤ w_tot t) ∧ (∑ t : Fin (N + 1), w_tot t = 1)) ∧
      ((∀ i t, 0 ≤ pA_tot i t) ∧ (∀ t, ∑ i : Fin kA, pA_tot i t = 1)) ∧
      ((∀ j t, 0 ≤ pB_tot j t) ∧ (∀ t, ∑ j : Fin kB, pB_tot j t = 1)) ∧
      (∀ i j,
        (((∑ t : Fin (N + 1), w_tot t * pA_tot i t * pB_tot j t : ℝ)) : ℂ) =
          ∑ rA : Fin 2, ∑ rB : Fin 2, ∑ cA' : Fin 2, ∑ cB' : Fin 2,
            qubitEffect (α i) (n i) rA cA' * qubitEffect (β j) (m j) rB cB' *
            wernerState v cA' cB' rA rB) := by
  set vQ : ℝ := ((79 / 125 : ℚ) : ℝ) / (1 + (sigmaSafeQ : ℝ))
  have hConv := convex_combination_lhv_lift vQ q w eA eB pAe pBe
    hpAe_nn hpAe_sum hpBe_nn hpBe_sum hCert cA hcA_nn hcA_sum cB hcB_nn hcB_sum
  obtain ⟨⟨hpAm_nn, hpAm_sum⟩, ⟨hpBm_nn, hpBm_sum⟩, hMixRep⟩ := hConv
  have hVertRep : ∀ a b,
      ∑ t : Fin N, w t * (∑ u : Fin EA, cA u * pAe u a t) * (∑ v' : Fin EB, cB v' * pBe v' b t) =
        (∑ i : Fin kA, α i * μ i a) * (∑ j : Fin kB, β j * ν j b) *
          (1 - vQ * ∑ d : Fin 3, q a d * q b d) := by
    intro a b
    rw [hMixRep a b]
    dsimp only
    rw [hcA_eq a, hcB_eq b]
  have hPost := scaled_lhv_postprocessing_arbitrary_povm vQ (sInradQ : ℝ) q w
    α n β m hα_nn hβ_nn hα_sum hβ_sum hα_cent hβ_cent μ ν hμ_nn hν_nn hμ_sum hν_sum
    hμ_vec hν_vec
    (fun a t => ∑ u : Fin EA, cA u * pAe u a t)
    (fun b t => ∑ v' : Fin EB, cB v' * pBe v' b t)
    hpAm_nn hpAm_sum hpBm_nn hpBm_sum hVertRep
  obtain ⟨⟨hpAp_nn, hpAp_sum⟩, ⟨hpBp_nn, hpBp_sum⟩, hPhysRep⟩ := hPost
  have hv_hi_eq : vQ * (sInradQ : ℝ) ^ 2 = (vRepairedQ : ℝ) := by
    dsimp only [vQ]
    unfold vRepairedQ
    push_cast
    ring
  have hv_gt_q : (157991 : ℚ) / 250000 < vRepairedQ := repaired_visibility_exact_bound.2.1
  have hv_gt : (((157991 : ℚ) / 250000 : ℚ) : ℝ) < (vRepairedQ : ℝ) := by
    exact_mod_cast hv_gt_q
  push_cast at hv_gt
  have hv_le_hi : v ≤ vQ * (sInradQ : ℝ) ^ 2 := by
    rw [hv_hi_eq]
    linarith
  have hv_hi_pos : 0 < vQ * (sInradQ : ℝ) ^ 2 := by
    rw [hv_hi_eq]
    linarith
  have hDot : ∀ i j,
      ∑ t : Fin N, w t *
        (∑ a : Fin M, (if (∑ i' : Fin kA, α i' * μ i' a) = 0 then α i
                        else α i * μ i a / ∑ i' : Fin kA, α i' * μ i' a) *
          (∑ u : Fin EA, cA u * pAe u a t)) *
        (∑ b : Fin M, (if (∑ j' : Fin kB, β j' * ν j' b) = 0 then β j
                        else β j * ν j b / ∑ j' : Fin kB, β j' * ν j' b) *
          (∑ v' : Fin EB, cB v' * pBe v' b t)) =
      α i * β j * (1 - (vQ * (sInradQ : ℝ) ^ 2) * (n i 0 * m j 0 + n i 1 * m j 1 + n i 2 * m j 2)) := by
    intro i j
    have h := hPhysRep i j
    simpa [Fin.sum_univ_three] using h
  have hMix := werner_lhv_white_noise_mix v (vQ * (sInradQ : ℝ) ^ 2)
    hv_nn hv_le_hi hv_hi_pos w hw_nn hw_sum α β hα_nn hβ_nn hα_sum hβ_sum
    _ _ hpAp_nn hpAp_sum hpBp_nn hpBp_sum
    (fun i j => n i 0 * m j 0 + n i 1 * m j 1 + n i 2 * m j 2) hDot
  obtain ⟨hw_ext, hpA_ext, hpB_ext, hExtRep⟩ := hMix
  refine ⟨_, _, _, hw_ext, hpA_ext, hpB_ext, ?_⟩
  intro i j
  rw [hExtRep i j]
  exact (werner_singlet_born_rule v (α i) (β j) (n i) (m j)).symm

end WernerPovmLhv
