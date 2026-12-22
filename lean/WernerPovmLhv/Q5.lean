import Mathlib.Data.Rat.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Common

/-!
# Exact Quadratic Field `ℚ(√5)` Arithmetic and Real Embedding

Sole author: Samuil Petkov.
Provides exact zero-float representation `Q5 = { a : ℚ, b : ℚ }` of `a + b√5`,
ring homomorphism laws into `ℝ`, and decidable positivity/non-negativity criteria
soundly linked to `ℝ` strictly within the standard Lean 4 kernel.
-/

namespace WernerPovmLhv

structure Q5 where
  a : ℚ
  b : ℚ
deriving DecidableEq, Repr

namespace Q5

def zero : Q5 := ⟨0, 0⟩
def one  : Q5 := ⟨1, 0⟩
def ofRat (q : ℚ) : Q5 := ⟨q, 0⟩
def phi  : Q5 := ⟨1 / 2, 1 / 2⟩
def iphi : Q5 := ⟨-1 / 2, 1 / 2⟩

def add (x y : Q5) : Q5 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Q5) : Q5 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : Q5) : Q5 := ⟨-x.a, -x.b⟩
def mul (x y : Q5) : Q5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Zero Q5 := ⟨zero⟩
instance : One Q5 := ⟨one⟩
instance : Add Q5 := ⟨add⟩
instance : Sub Q5 := ⟨sub⟩
instance : Neg Q5 := ⟨neg⟩
instance : Mul Q5 := ⟨mul⟩

noncomputable def toReal (x : Q5) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5

@[simp] theorem toReal_zero : (0 : Q5).toReal = 0 := by
  change (0 : ℚ).cast + (0 : ℚ).cast * Real.sqrt 5 = 0
  simp

@[simp] theorem toReal_one : (1 : Q5).toReal = 1 := by
  change (1 : ℚ).cast + (0 : ℚ).cast * Real.sqrt 5 = 1
  simp

@[simp] theorem toReal_ofRat (q : ℚ) : (ofRat q).toReal = (q : ℝ) := by
  simp [ofRat, toReal]

theorem toReal_add (x y : Q5) : (x + y).toReal = x.toReal + y.toReal := by
  change ((x.a + y.a : ℚ) : ℝ) + ((x.b + y.b : ℚ) : ℝ) * Real.sqrt 5 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) + ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 5)
  push_cast
  ring

theorem toReal_sub (x y : Q5) : (x - y).toReal = x.toReal - y.toReal := by
  change ((x.a - y.a : ℚ) : ℝ) + ((x.b - y.b : ℚ) : ℝ) * Real.sqrt 5 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) - ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 5)
  push_cast
  ring

theorem toReal_neg (x : Q5) : (-x).toReal = -x.toReal := by
  change ((-x.a : ℚ) : ℝ) + ((-x.b : ℚ) : ℝ) * Real.sqrt 5 =
    -((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5)
  push_cast
  ring

theorem toReal_mul (x y : Q5) : (x * y).toReal = x.toReal * y.toReal := by
  change ((x.a * y.a + 5 * x.b * y.b : ℚ) : ℝ) + ((x.a * y.b + x.b * y.a : ℚ) : ℝ) * Real.sqrt 5 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 5)
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  push_cast
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * h5

/-- Exact decidable strict positivity test for `a + b√5 > 0`. -/
def isPosBool (x : Q5) : Bool :=
  if 0 < x.a && 0 ≤ x.b then true
  else if 0 ≤ x.a && 0 < x.b then true
  else if x.a ≤ 0 && x.b ≤ 0 then false
  else if 0 < x.a && x.b < 0 then decide (5 * x.b * x.b < x.a * x.a)
  else decide (x.a * x.a < 5 * x.b * x.b)

/-- Exact decidable non-negativity test for `a + b√5 ≥ 0`. -/
def isNonnegBool (x : Q5) : Bool :=
  decide (x = 0) || x.isPosBool

private theorem sqrt5_pos : (0 : ℝ) < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by norm_num)

theorem isPosBool_sound {x : Q5} (h : x.isPosBool = true) : 0 < x.toReal := by
  unfold isPosBool at h
  unfold toReal
  have hs : (0 : ℝ) < Real.sqrt 5 := sqrt5_pos
  have hs2 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  by_cases h1 : 0 < x.a ∧ 0 ≤ x.b
  · have ha : (0 : ℝ) < x.a := by exact_mod_cast h1.1
    have hb : (0 : ℝ) ≤ x.b := by exact_mod_cast h1.2
    nlinarith
  · have h1b : (decide (0 < x.a) && decide (0 ≤ x.b)) = false := by
      rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; exact not_and_or.mp h1
    simp only [h1b, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : 0 ≤ x.a ∧ 0 < x.b
    · have ha : (0 : ℝ) ≤ x.a := by exact_mod_cast h2.1
      have hb : (0 : ℝ) < x.b := by exact_mod_cast h2.2
      nlinarith
    · have h2b : (decide (0 ≤ x.a) && decide (0 < x.b)) = false := by
        rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; exact not_and_or.mp h2
      simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : x.a ≤ 0 ∧ x.b ≤ 0
      · have h3b : (decide (x.a ≤ 0) && decide (x.b ≤ 0)) = true := by
          simp [h3.1, h3.2]
        simp [h3b] at h
      · have h3b : (decide (x.a ≤ 0) && decide (x.b ≤ 0)) = false := by
          rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; exact not_and_or.mp h3
        simp only [h3b, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h4 : 0 < x.a ∧ x.b < 0
        · have h4b : (decide (0 < x.a) && decide (x.b < 0)) = true := by
            simp [h4.1, h4.2]
          simp only [h4b, ↓reduceIte, decide_eq_true_eq] at h
          have hq : (5 : ℝ) * (x.b : ℝ) * (x.b : ℝ) < (x.a : ℝ) * (x.a : ℝ) := by
            exact_mod_cast h
          have ha : (0 : ℝ) < x.a := by exact_mod_cast h4.1
          have hb : (x.b : ℝ) < 0 := by exact_mod_cast h4.2
          have hprod : ((x.a : ℝ) - (x.b : ℝ) * Real.sqrt 5) *
              ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) > 0 := by
            nlinarith [hs2]
          have hsub : 0 < (x.a : ℝ) - (x.b : ℝ) * Real.sqrt 5 := by nlinarith
          nlinarith
        · have h4b : (decide (0 < x.a) && decide (x.b < 0)) = false := by
            rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; exact not_and_or.mp h4
          simp only [h4b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
          have hq : (x.a : ℝ) * (x.a : ℝ) < (5 : ℝ) * (x.b : ℝ) * (x.b : ℝ) := by
            exact_mod_cast h
          have hb_pos : 0 < x.b := by
            by_contra hbn
            have hbn' : x.b ≤ 0 := le_of_not_gt hbn
            by_cases ha_pos : 0 < x.a
            · by_cases hb0 : x.b = 0
              · exact h1 ⟨ha_pos, le_of_eq hb0.symm⟩
              · exact h4 ⟨ha_pos, lt_of_le_of_ne hbn' hb0⟩
            · exact h3 ⟨le_of_not_gt ha_pos, hbn'⟩
          have ha_nonpos : x.a ≤ 0 := by
            by_contra han
            exact h1 ⟨lt_of_not_ge han, le_of_lt hb_pos⟩
          have ha : (x.a : ℝ) ≤ 0 := by exact_mod_cast ha_nonpos
          have hb : (0 : ℝ) < x.b := by exact_mod_cast hb_pos
          have hprod : ((x.b : ℝ) * Real.sqrt 5 - (x.a : ℝ)) *
              ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) > 0 := by
            nlinarith [hs2]
          have hdiff : 0 < (x.b : ℝ) * Real.sqrt 5 - (x.a : ℝ) := by nlinarith
          nlinarith

theorem isNonnegBool_sound {x : Q5} (h : x.isNonnegBool = true) : 0 ≤ x.toReal := by
  unfold isNonnegBool at h
  rcases Bool.or_eq_true_iff.mp h with heq | hpos
  · have hx : x = 0 := of_decide_eq_true heq
    rw [hx, toReal_zero]
  · exact le_of_lt (isPosBool_sound hpos)

end Q5
end WernerPovmLhv
