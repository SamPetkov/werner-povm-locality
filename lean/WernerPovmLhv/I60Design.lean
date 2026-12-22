import WernerPovmLhv.Q5

/-!
# Exact `I_60` Icosahedral Rotation Group and Symbolic Spherical 2-Design Proof

Sole author: Samuil Petkov.
All 60 proper icosahedral rotations are stored as exact integer pairs `4 * g ∈ ℤ[√5]^{3×3}`.
We prove in the Lean 4.31.0 kernel (strictly standard foundations):
1. Every `g ∈ I_60` is strictly orthogonal (`g * gᵀ = I₃`) with `det g = +1`.
2. Exact spherical 2-design: for EVERY real vector `u = (u₀, u₁, u₂) ∈ ℝ³`,
   all 5 traceless quadratic moments `∑_{g ∈ I_60} B₅(g · u) = 0` identically!
-/

namespace WernerPovmLhv

structure Z5 where
  a : ℤ
  b : ℤ
deriving DecidableEq, Repr

namespace Z5
def zero : Z5 := ⟨0, 0⟩
def add (x y : Z5) : Z5 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Z5) : Z5 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : Z5) : Z5 := ⟨-x.a, -x.b⟩
def mul (x y : Z5) : Z5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩
instance : Zero Z5 := ⟨zero⟩
instance : Add Z5 := ⟨add⟩
instance : Sub Z5 := ⟨sub⟩
instance : Neg Z5 := ⟨neg⟩
instance : Mul Z5 := ⟨mul⟩

noncomputable def toReal (x : Z5) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5

@[simp] theorem toReal_zero : (0 : Z5).toReal = 0 := by
  change (0 : ℤ).cast + (0 : ℤ).cast * Real.sqrt 5 = 0; simp

theorem toReal_add (x y : Z5) : (x + y).toReal = x.toReal + y.toReal := by
  change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * Real.sqrt 5 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) + ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 5)
  push_cast; ring

theorem toReal_sub (x y : Z5) : (x - y).toReal = x.toReal - y.toReal := by
  change ((x.a - y.a : ℤ) : ℝ) + ((x.b - y.b : ℤ) : ℝ) * Real.sqrt 5 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) - ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 5)
  push_cast; ring

theorem toReal_mul (x y : Z5) : (x * y).toReal = x.toReal * y.toReal := by
  change ((x.a * y.a + 5 * x.b * y.b : ℤ) : ℝ) + ((x.a * y.b + x.b * y.a : ℤ) : ℝ) * Real.sqrt 5 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 5)
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  push_cast; linear_combination -(x.b : ℝ) * (y.b : ℝ) * h5

def isPosBool (x : Z5) : Bool :=
  if 0 < x.a && 0 ≤ x.b then true
  else if 0 ≤ x.a && 0 < x.b then true
  else if x.a ≤ 0 && x.b ≤ 0 then false
  else if 0 < x.a && x.b < 0 then decide (5 * x.b * x.b < x.a * x.a)
  else decide (x.a * x.a < 5 * x.b * x.b)

def isNonnegBool (x : Z5) : Bool := decide (x = 0) || x.isPosBool

theorem isPosBool_sound {x : Z5} (h : x.isPosBool = true) : 0 < x.toReal := by
  have hq : (Q5.mk (x.a : ℚ) (x.b : ℚ)).isPosBool = true := by
    unfold Q5.isPosBool
    unfold isPosBool at h
    dsimp only
    rw [show decide ((0 : ℚ) < x.a) = decide (0 < x.a) from decide_eq_decide.mpr (by norm_cast),
        show decide ((0 : ℚ) ≤ x.b) = decide (0 ≤ x.b) from decide_eq_decide.mpr (by norm_cast),
        show decide ((0 : ℚ) ≤ x.a) = decide (0 ≤ x.a) from decide_eq_decide.mpr (by norm_cast),
        show decide ((0 : ℚ) < x.b) = decide (0 < x.b) from decide_eq_decide.mpr (by norm_cast),
        show decide ((x.a : ℚ) ≤ 0) = decide (x.a ≤ 0) from decide_eq_decide.mpr (by norm_cast),
        show decide ((x.b : ℚ) ≤ 0) = decide (x.b ≤ 0) from decide_eq_decide.mpr (by norm_cast),
        show decide ((x.b : ℚ) < 0) = decide (x.b < 0) from decide_eq_decide.mpr (by norm_cast),
        show decide (5 * (x.b : ℚ) * (x.b : ℚ) < (x.a : ℚ) * (x.a : ℚ)) = decide (5 * x.b * x.b < x.a * x.a) from decide_eq_decide.mpr (by norm_cast),
        show decide ((x.a : ℚ) * (x.a : ℚ) < 5 * (x.b : ℚ) * (x.b : ℚ)) = decide (x.a * x.a < 5 * x.b * x.b) from decide_eq_decide.mpr (by norm_cast)]
    exact h
  have hr := Q5.isPosBool_sound hq
  unfold Q5.toReal at hr; unfold toReal; simpa using hr

theorem isNonnegBool_sound {x : Z5} (h : x.isNonnegBool = true) : 0 ≤ x.toReal := by
  unfold isNonnegBool at h
  rcases Bool.or_eq_true_iff.mp h with heq | hpos
  · have hx : x = 0 := of_decide_eq_true heq; rw [hx, toReal_zero]
  · exact le_of_lt (isPosBool_sound hpos)

end Z5

abbrev Vec3Z5 := Z5 × Z5 × Z5
abbrev Mat3Z5 := Vec3Z5 × Vec3Z5 × Vec3Z5

def vdotZ5 (u v : Vec3Z5) : Z5 := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def vcrossZ5 (u v : Vec3Z5) : Vec3Z5 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)
def vsubZ5 (u v : Vec3Z5) : Vec3Z5 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

def checkSO3Scaled4 (M : Mat3Z5) : Bool :=
  let r0 := M.1; let r1 := M.2.1; let r2 := M.2.2
  decide (vdotZ5 r0 r0 = ⟨16, 0⟩) && decide (vdotZ5 r1 r1 = ⟨16, 0⟩) && decide (vdotZ5 r2 r2 = ⟨16, 0⟩) &&
  decide (vdotZ5 r0 r1 = 0) && decide (vdotZ5 r0 r2 = 0) && decide (vdotZ5 r1 r2 = 0) &&
  decide (vdotZ5 r0 (vcrossZ5 r1 r2) = ⟨64, 0⟩)

/-- All 60 proper icosahedral rotations scaled by 4 (`4 * g ∈ ℤ[√5]^{3×3}`). -/
def i60Scaled4 : List Mat3Z5 := [
  ((⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩)),
  ((⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩), (⟨1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩), (⟨-1, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩)),
  ((⟨1, -1⟩, ⟨-2, 0⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩), (⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩)),
  ((⟨1, -1⟩, ⟨2, 0⟩, ⟨1, 1⟩), (⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩), (⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 0⟩)),
  ((⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩), (⟨-1, -1⟩, ⟨-1, 1⟩, ⟨2, 0⟩), (⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩)),
  ((⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩), (⟨-1, 1⟩, ⟨2, 0⟩, ⟨-1, -1⟩), (⟨-2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩)),
  ((⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 0⟩), (⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩), (⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩)),
  ((⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩), (⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩), (⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩), (⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩)),
  ((⟨-1, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩), (⟨-2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩), (⟨-1, -1⟩, ⟨1, -1⟩, ⟨2, 0⟩)),
  ((⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩), (⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩), (⟨1, -1⟩, ⟨2, 0⟩, ⟨-1, -1⟩)),
  ((⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩)),
  ((⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩), (⟨-1, -1⟩, ⟨1, -1⟩, ⟨2, 0⟩), (⟨1, -1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩)),
  ((⟨1, -1⟩, ⟨-2, 0⟩, ⟨1, 1⟩), (⟨-2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩), (⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩)),
  ((⟨1, -1⟩, ⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩), (⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩)),
  ((⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩), (⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 0⟩), (⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩)),
  ((⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩), (⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩), (⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩)),
  ((⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩), (⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)),
  ((⟨-1, -1⟩, ⟨1, -1⟩, ⟨2, 0⟩), (⟨-1, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩), (⟨-2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩)),
  ((⟨-2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩), (⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩), (⟨-1, 1⟩, ⟨2, 0⟩, ⟨-1, -1⟩)),
  ((⟨1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩), (⟨-1, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩)),
  ((⟨2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩), (⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩), (⟨1, -1⟩, ⟨-2, 0⟩, ⟨1, 1⟩)),
  ((⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩), (⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 0⟩), (⟨1, -1⟩, ⟨2, 0⟩, ⟨1, 1⟩)),
  ((⟨-1, -1⟩, ⟨-1, 1⟩, ⟨2, 0⟩), (⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩)),
  ((⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩), (⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)),
  ((⟨-1, 1⟩, ⟨2, 0⟩, ⟨-1, -1⟩), (⟨-2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩), (⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩)),
  ((⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩), (⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩), (⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 0⟩)),
  ((⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩), (⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩), (⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩)),
  ((⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩)),
  ((⟨-2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩), (⟨-1, -1⟩, ⟨1, -1⟩, ⟨2, 0⟩), (⟨-1, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩)),
  ((⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩), (⟨1, -1⟩, ⟨2, 0⟩, ⟨-1, -1⟩), (⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩)),
  ((⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩), (⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)),
  ((⟨-1, -1⟩, ⟨1, -1⟩, ⟨2, 0⟩), (⟨1, -1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩), (⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩)),
  ((⟨-2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩), (⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩), (⟨1, -1⟩, ⟨-2, 0⟩, ⟨1, 1⟩)),
  ((⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩), (⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩), (⟨1, -1⟩, ⟨2, 0⟩, ⟨1, 1⟩)),
  ((⟨1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩), (⟨1, -1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩), (⟨-2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩)),
  ((⟨2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩), (⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩), (⟨-1, 1⟩, ⟨2, 0⟩, ⟨-1, -1⟩)),
  ((⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩), (⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩), (⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩)),
  ((⟨-1, -1⟩, ⟨-1, 1⟩, ⟨2, 0⟩), (⟨1, -1⟩, ⟨2, 0⟩, ⟨-1, -1⟩), (⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩)),
  ((⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩), (⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)),
  ((⟨-1, 1⟩, ⟨2, 0⟩, ⟨-1, -1⟩), (⟨2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩), (⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩)),
  ((⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩), (⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩), (⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩)),
  ((⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩), (⟨-1, -1⟩, ⟨-1, 1⟩, ⟨2, 0⟩), (⟨1, -1⟩, ⟨2, 0⟩, ⟨-1, -1⟩)),
  ((⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩)),
  ((⟨-2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩), (⟨1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩), (⟨1, -1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩), (⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩)),
  ((⟨1, -1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩), (⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩), (⟨-1, -1⟩, ⟨1, -1⟩, ⟨2, 0⟩)),
  ((⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩), (⟨1, -1⟩, ⟨-2, 0⟩, ⟨1, 1⟩), (⟨-2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩)),
  ((⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩), (⟨1, -1⟩, ⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩)),
  ((⟨1, -1⟩, ⟨2, 0⟩, ⟨-1, -1⟩), (⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩), (⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩)),
  ((⟨1, -1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩), (⟨-2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩), (⟨1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩)),
  ((⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩), (⟨-1, 1⟩, ⟨2, 0⟩, ⟨-1, -1⟩), (⟨2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩)),
  ((⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩), (⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩), (⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩)),
  ((⟨1, -1⟩, ⟨2, 0⟩, ⟨-1, -1⟩), (⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩), (⟨-1, -1⟩, ⟨-1, 1⟩, ⟨2, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩), (⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩)),
  ((⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 0⟩), (⟨1, -1⟩, ⟨2, 0⟩, ⟨1, 1⟩), (⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩)),
  ((⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩), (⟨-1, -1⟩, ⟨-1, 1⟩, ⟨2, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩), (⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩)),
  ((⟨-1, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩), (⟨1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩)),
  ((⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩), (⟨1, -1⟩, ⟨-2, 0⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩))
]

def checkAllDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => decide (x = y))) && checkAllDistinct xs

theorem i60_length : i60Scaled4.length = 60 := by decide

theorem i60_all_distinct : checkAllDistinct i60Scaled4 = true := by decide

theorem i60_all_SO3 : i60Scaled4.all checkSO3Scaled4 = true := by decide

/-- Helper returning the entry `(row, col)` of a `Mat3Z5`. -/
def matEntry (M : Mat3Z5) (r c : Fin 3) : Z5 :=
  let row := match r with | ⟨0, _⟩ => M.1 | ⟨1, _⟩ => M.2.1 | ⟨2, _⟩ => M.2.2
  match c with | ⟨0, _⟩ => row.1 | ⟨1, _⟩ => row.2.1 | ⟨2, _⟩ => row.2.2

/-- Exact symbolic sum of quadratic cross-terms `∑_{g ∈ I_60} (4g)_{r1,c1} * (4g)_{r2,c2}` in `ℤ[√5]`. -/
def quadSumZ5 (r1 r2 c1 c2 : Fin 3) : Z5 :=
  i60Scaled4.foldl (fun acc M => acc + matEntry M r1 c1 * matEntry M r2 c2) 0

/-- Exact `I_60` spherical 2-design identity on all 5 traceless quadratic basis forms:
    for every `(c1, c2) ∈ Fin 3 × Fin 3`,
    - `∑ (4g)_{0,c1}(4g)_{0,c2} - (4g)_{2,c1}(4g)_{2,c2} = 0` (`x² - z²`)
    - `∑ (4g)_{1,c1}(4g)_{1,c2} - (4g)_{2,c1}(4g)_{2,c2} = 0` (`y² - z²`)
    - `∑ (4g)_{0,c1}(4g)_{1,c2} = 0` (`xy`)
    - `∑ (4g)_{0,c1}(4g)_{2,c2} = 0` (`xz`)
    - `∑ (4g)_{1,c1}(4g)_{2,c2} = 0` (`yz`) -/
def checkAllB5Zero : Bool :=
  let pairs : List (Fin 3 × Fin 3) := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]
  pairs.all fun (c1, c2) =>
    decide (quadSumZ5 0 0 c1 c2 - quadSumZ5 2 2 c1 c2 = 0) &&
    decide (quadSumZ5 1 1 c1 c2 - quadSumZ5 2 2 c1 c2 = 0) &&
    decide (quadSumZ5 0 1 c1 c2 = 0) &&
    decide (quadSumZ5 0 2 c1 c2 = 0) &&
    decide (quadSumZ5 1 2 c1 c2 = 0)

theorem i60_b5_monomial_coeffs_zero : checkAllB5Zero = true := by decide

/-- Real action of `(4g)` on `u ∈ ℝ³`. -/
noncomputable def applyMat4Real (M : Mat3Z5) (u : Fin 3 → ℝ) (r : Fin 3) : ℝ :=
  (matEntry M r 0).toReal * u 0 + (matEntry M r 1).toReal * u 1 + (matEntry M r 2).toReal * u 2

private theorem foldl_toReal_sum (L : List Mat3Z5) (r1 r2 c1 c2 : Fin 3) (init : Z5) :
    (L.foldl (fun acc M => acc + matEntry M r1 c1 * matEntry M r2 c2) init).toReal =
    init.toReal + (L.map (fun M => (matEntry M r1 c1).toReal * (matEntry M r2 c2).toReal)).sum := by
  induction L generalizing init with
  | nil => simp
  | cons M rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, Z5.toReal_add, Z5.toReal_mul]
    ring

theorem quadSumReal_eq (r1 r2 c1 c2 : Fin 3) :
    (i60Scaled4.map (fun M => (matEntry M r1 c1).toReal * (matEntry M r2 c2).toReal)).sum =
    (quadSumZ5 r1 r2 c1 c2).toReal := by
  unfold quadSumZ5
  have h := foldl_toReal_sum i60Scaled4 r1 r2 c1 c2 0
  simp only [Z5.toReal_zero, zero_add] at h
  exact h.symm

private theorem list_sum_linear_comb (L : List Mat3Z5) (f : Mat3Z5 → Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) :
    (L.map (fun M =>
      f M 0 0 * (u 0 * u 0) + f M 0 1 * (u 0 * u 1) + f M 0 2 * (u 0 * u 2) +
      f M 1 0 * (u 1 * u 0) + f M 1 1 * (u 1 * u 1) + f M 1 2 * (u 1 * u 2) +
      f M 2 0 * (u 2 * u 0) + f M 2 1 * (u 2 * u 1) + f M 2 2 * (u 2 * u 2))).sum =
    (L.map (fun M => f M 0 0)).sum * (u 0 * u 0) + (L.map (fun M => f M 0 1)).sum * (u 0 * u 1) +
    (L.map (fun M => f M 0 2)).sum * (u 0 * u 2) + (L.map (fun M => f M 1 0)).sum * (u 1 * u 0) +
    (L.map (fun M => f M 1 1)).sum * (u 1 * u 1) + (L.map (fun M => f M 1 2)).sum * (u 1 * u 2) +
    (L.map (fun M => f M 2 0)).sum * (u 2 * u 0) + (L.map (fun M => f M 2 1)).sum * (u 2 * u 1) +
    (L.map (fun M => f M 2 2)).sum * (u 2 * u 2) := by
  induction L with
  | nil => simp
  | cons M rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Universal symbolic `I_60` 2-design theorem: for EVERY `u ∈ ℝ³`, all 5 traceless quadratic
    moments `(B₅)_m(g · u)` sum to `0` over `I_60` (shown for `4g · u`, and `1/16` factors out). -/
theorem i60_exact_2design_offdiag (r1 r2 : Fin 3)
    (hcoeff : ∀ c1 c2 : Fin 3, quadSumZ5 r1 r2 c1 c2 = 0) (u : Fin 3 → ℝ) :
    (i60Scaled4.map (fun M => applyMat4Real M u r1 * applyMat4Real M u r2)).sum = 0 := by
  have hexp : ∀ M : Mat3Z5,
      applyMat4Real M u r1 * applyMat4Real M u r2 =
      ((matEntry M r1 0).toReal * (matEntry M r2 0).toReal) * (u 0 * u 0) +
      ((matEntry M r1 0).toReal * (matEntry M r2 1).toReal) * (u 0 * u 1) +
      ((matEntry M r1 0).toReal * (matEntry M r2 2).toReal) * (u 0 * u 2) +
      ((matEntry M r1 1).toReal * (matEntry M r2 0).toReal) * (u 1 * u 0) +
      ((matEntry M r1 1).toReal * (matEntry M r2 1).toReal) * (u 1 * u 1) +
      ((matEntry M r1 1).toReal * (matEntry M r2 2).toReal) * (u 1 * u 2) +
      ((matEntry M r1 2).toReal * (matEntry M r2 0).toReal) * (u 2 * u 0) +
      ((matEntry M r1 2).toReal * (matEntry M r2 1).toReal) * (u 2 * u 1) +
      ((matEntry M r1 2).toReal * (matEntry M r2 2).toReal) * (u 2 * u 2) := by
    intro M; unfold applyMat4Real; ring
  simp_rw [hexp]
  rw [list_sum_linear_comb i60Scaled4 (fun M c1 c2 => (matEntry M r1 c1).toReal * (matEntry M r2 c2).toReal) u]
  simp_rw [quadSumReal_eq, hcoeff, Z5.toReal_zero]
  ring

theorem i60_exact_2design_diag_diff (r1 r2 : Fin 3)
    (hcoeff : ∀ c1 c2 : Fin 3, quadSumZ5 r1 r1 c1 c2 - quadSumZ5 r2 r2 c1 c2 = 0) (u : Fin 3 → ℝ) :
    (i60Scaled4.map (fun M => applyMat4Real M u r1 * applyMat4Real M u r1 -
                              applyMat4Real M u r2 * applyMat4Real M u r2)).sum = 0 := by
  have hexp : ∀ M : Mat3Z5,
      applyMat4Real M u r1 * applyMat4Real M u r1 - applyMat4Real M u r2 * applyMat4Real M u r2 =
      ((matEntry M r1 0).toReal * (matEntry M r1 0).toReal - (matEntry M r2 0).toReal * (matEntry M r2 0).toReal) * (u 0 * u 0) +
      ((matEntry M r1 0).toReal * (matEntry M r1 1).toReal - (matEntry M r2 0).toReal * (matEntry M r2 1).toReal) * (u 0 * u 1) +
      ((matEntry M r1 0).toReal * (matEntry M r1 2).toReal - (matEntry M r2 0).toReal * (matEntry M r2 2).toReal) * (u 0 * u 2) +
      ((matEntry M r1 1).toReal * (matEntry M r1 0).toReal - (matEntry M r2 1).toReal * (matEntry M r2 0).toReal) * (u 1 * u 0) +
      ((matEntry M r1 1).toReal * (matEntry M r1 1).toReal - (matEntry M r2 1).toReal * (matEntry M r2 1).toReal) * (u 1 * u 1) +
      ((matEntry M r1 1).toReal * (matEntry M r1 2).toReal - (matEntry M r2 1).toReal * (matEntry M r2 2).toReal) * (u 1 * u 2) +
      ((matEntry M r1 2).toReal * (matEntry M r1 0).toReal - (matEntry M r2 2).toReal * (matEntry M r2 0).toReal) * (u 2 * u 0) +
      ((matEntry M r1 2).toReal * (matEntry M r1 1).toReal - (matEntry M r2 2).toReal * (matEntry M r2 1).toReal) * (u 2 * u 1) +
      ((matEntry M r1 2).toReal * (matEntry M r1 2).toReal - (matEntry M r2 2).toReal * (matEntry M r2 2).toReal) * (u 2 * u 2) := by
    intro M; unfold applyMat4Real; ring
  simp_rw [hexp]
  rw [list_sum_linear_comb i60Scaled4 (fun M c1 c2 =>
      (matEntry M r1 c1).toReal * (matEntry M r1 c2).toReal - (matEntry M r2 c1).toReal * (matEntry M r2 c2).toReal) u]
  have hsub : ∀ c1 c2 : Fin 3,
      (i60Scaled4.map (fun M => (matEntry M r1 c1).toReal * (matEntry M r1 c2).toReal -
                                (matEntry M r2 c1).toReal * (matEntry M r2 c2).toReal)).sum = 0 := by
    intro c1 c2
    have hmap : ∀ L : List Mat3Z5, (L.map (fun M => (matEntry M r1 c1).toReal * (matEntry M r1 c2).toReal -
        (matEntry M r2 c1).toReal * (matEntry M r2 c2).toReal)).sum =
        (L.map (fun M => (matEntry M r1 c1).toReal * (matEntry M r1 c2).toReal)).sum -
        (L.map (fun M => (matEntry M r2 c1).toReal * (matEntry M r2 c2).toReal)).sum := by
      intro L; induction L with | nil => simp | cons h t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hmap, quadSumReal_eq, quadSumReal_eq, ← Z5.toReal_sub, hcoeff c1 c2, Z5.toReal_zero]
  simp_rw [hsub]
  ring

theorem i60_exact_2design_all5 (u : Fin 3 → ℝ) :
    (i60Scaled4.map (fun M => applyMat4Real M u 0 * applyMat4Real M u 0 - applyMat4Real M u 2 * applyMat4Real M u 2)).sum = 0 ∧
    (i60Scaled4.map (fun M => applyMat4Real M u 1 * applyMat4Real M u 1 - applyMat4Real M u 2 * applyMat4Real M u 2)).sum = 0 ∧
    (i60Scaled4.map (fun M => applyMat4Real M u 0 * applyMat4Real M u 1)).sum = 0 ∧
    (i60Scaled4.map (fun M => applyMat4Real M u 0 * applyMat4Real M u 2)).sum = 0 ∧
    (i60Scaled4.map (fun M => applyMat4Real M u 1 * applyMat4Real M u 2)).sum = 0 := by
  refine ⟨i60_exact_2design_diag_diff 0 2 (by decide) u,
          i60_exact_2design_diag_diff 1 2 (by decide) u,
          i60_exact_2design_offdiag 0 1 (by decide) u,
          i60_exact_2design_offdiag 0 2 (by decide) u,
          i60_exact_2design_offdiag 1 2 (by decide) u⟩

end WernerPovmLhv
