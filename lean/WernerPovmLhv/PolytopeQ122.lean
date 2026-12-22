import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import WernerPovmLhv.I60Design

/-!
# Exact `ℚ(√5)` 122-Vertex Circumscribed Polytope `Q_122 ⊃ (1000032/1000000) B³` & Scaled POVM Reduction

Sole author: Samuil Petkov.
1. Stores all 122 vertices `D_Q · q_a ∈ ℤ[√5]³` and all 240 triangular faces of `Q_122`.
2. Proves in the Lean 4.31.0 kernel via standard `decide`:
   - Every face `F = (i₀, i₁, i₂)` has outward normal `f = (q_{i₁}-q_{i₀}) × (q_{i₂}-q_{i₀})` and
     offset `d = f · q_{i₀} > 0` satisfying BOTH `d² > D_Q² · ‖f‖²` (`B³ ⊂ int(H_F)`) AND the
     strengthened inradius bound `31250² · d² > 31251² · D_Q² · ‖f‖²` (`(1000032/1000000) B³ ⊂ int(H_F)`).
   - All 122 vertices satisfy `f · q_a ≤ d` on every face (`q122_all_240_faces_supporting`).
   - Exact antipodal pairing `q_{i+61} = -q_i` (`q122_antipodal`).
3. Proves `halfspace_contains_scaled_ball` and `scaled_finite_vertex_povm_reduction`:
   given any scaled barycentric decomposition `s · n_i = ∑_a μ_{i,a} q_a`, `s · m_j = ∑_b ν_{j,b} q_b`,
   proves membership `α̃, β̃ ∈ 𝒫_Q` (`≥ 0`, sum to `1`, centered), proves valid normalized conditional
   post-processing kernels on ALL columns (including zero-weight columns), and proves exact
   reproduction of Werner singlet probabilities at boosted visibility `v · s²`.
   (Honest scope note: Euler-tight facet exhaustion `F = 2V - 4 = 240` closing `s B³ ⊂ conv(Q_122)`
   is verified independently in exact `ℚ(√5)` by `src/verify_werner_povm.py` Stage 2.)
-/

namespace WernerPovmLhv

instance : Inhabited Z5 := ⟨Z5.zero⟩

def D_Q122 : ℤ := 800000000000
def D_Q122_sq : Z5 := ⟨640000000000000000000000, 0⟩
/-- Strengthened inradius `s = 1000032 / 1000000 = 31251 / 31250`: `31250²` and `31251² · D_Q²`. -/
def S_DEN_SQ : Z5 := ⟨976562500, 0⟩
def S_NUM_SQ_DQ_SQ : Z5 := ⟨625040000640000000000000000000000, 0⟩

def q122Verts : List Vec3Z5 := [
  (⟨429504000000, 0⟩, ⟨0, 0⟩, ⟨214752000000, 214752000000⟩),
  (⟨214752000000, 214752000000⟩, ⟨-429504000000, 0⟩, ⟨0, 0⟩),
  (⟨429504000000, 0⟩, ⟨0, 0⟩, ⟨-214752000000, -214752000000⟩),
  (⟨0, 0⟩, ⟨214752000000, 214752000000⟩, ⟨-429504000000, 0⟩),
  (⟨0, 0⟩, ⟨214752000000, 214752000000⟩, ⟨429504000000, 0⟩),
  (⟨-214752000000, -214752000000⟩, ⟨-429504000000, 0⟩, ⟨0, 0⟩),
  (⟨471672000000, 0⟩, ⟨471672000000, 0⟩, ⟨471672000000, 0⟩),
  (⟨0, 0⟩, ⟨-235836000000, 235836000000⟩, ⟨235836000000, 235836000000⟩),
  (⟨0, 0⟩, ⟨235836000000, -235836000000⟩, ⟨235836000000, 235836000000⟩),
  (⟨471672000000, 0⟩, ⟨-471672000000, 0⟩, ⟨471672000000, 0⟩),
  (⟨235836000000, 235836000000⟩, ⟨0, 0⟩, ⟨-235836000000, 235836000000⟩),
  (⟨-235836000000, 235836000000⟩, ⟨-235836000000, -235836000000⟩, ⟨0, 0⟩),
  (⟨471672000000, 0⟩, ⟨-471672000000, 0⟩, ⟨-471672000000, 0⟩),
  (⟨235836000000, 235836000000⟩, ⟨0, 0⟩, ⟨235836000000, -235836000000⟩),
  (⟨471672000000, 0⟩, ⟨471672000000, 0⟩, ⟨-471672000000, 0⟩),
  (⟨-235836000000, 235836000000⟩, ⟨235836000000, 235836000000⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨816960000000, 0⟩),
  (⟨-204240000000, 204240000000⟩, ⟨-408480000000, 0⟩, ⟨204240000000, 204240000000⟩),
  (⟨204240000000, 204240000000⟩, ⟨204240000000, -204240000000⟩, ⟨408480000000, 0⟩),
  (⟨204240000000, 204240000000⟩, ⟨-204240000000, 204240000000⟩, ⟨408480000000, 0⟩),
  (⟨-204240000000, 204240000000⟩, ⟨408480000000, 0⟩, ⟨204240000000, 204240000000⟩),
  (⟨408480000000, 0⟩, ⟨-204240000000, -204240000000⟩, ⟨-204240000000, 204240000000⟩),
  (⟨408480000000, 0⟩, ⟨-204240000000, -204240000000⟩, ⟨204240000000, -204240000000⟩),
  (⟨204240000000, 204240000000⟩, ⟨204240000000, -204240000000⟩, ⟨-408480000000, 0⟩),
  (⟨816960000000, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩),
  (⟨-204240000000, 204240000000⟩, ⟨-408480000000, 0⟩, ⟨-204240000000, -204240000000⟩),
  (⟨-204240000000, 204240000000⟩, ⟨408480000000, 0⟩, ⟨-204240000000, -204240000000⟩),
  (⟨204240000000, 204240000000⟩, ⟨-204240000000, 204240000000⟩, ⟨-408480000000, 0⟩),
  (⟨0, 0⟩, ⟨816960000000, 0⟩, ⟨0, 0⟩),
  (⟨408480000000, 0⟩, ⟨204240000000, 204240000000⟩, ⟨204240000000, -204240000000⟩),
  (⟨408480000000, 0⟩, ⟨204240000000, 204240000000⟩, ⟨-204240000000, 204240000000⟩),
  (⟨474487421238, 0⟩, ⟨236480893542, 0⟩, ⟨355484157390, 119003263848⟩),
  (⟨238006527696, 0⟩, ⟨-118240446771, 118240446771⟩, ⟨237243710619, 237243710619⟩),
  (⟨238006527696, 0⟩, ⟨118240446771, -118240446771⟩, ⟨237243710619, 237243710619⟩),
  (⟨474487421238, 0⟩, ⟨-236480893542, 0⟩, ⟨355484157390, 119003263848⟩),
  (⟨356246974467, 118240446771⟩, ⟨0, 0⟩, ⟨762817077, 237243710619⟩),
  (⟨237243710619, 237243710619⟩, ⟨-238006527696, 0⟩, ⟨-118240446771, 118240446771⟩),
  (⟨355484157390, 119003263848⟩, ⟨-474487421238, 0⟩, ⟨236480893542, 0⟩),
  (⟨762817077, 237243710619⟩, ⟨-356246974467, -118240446771⟩, ⟨0, 0⟩),
  (⟨355484157390, 119003263848⟩, ⟨-474487421238, 0⟩, ⟨-236480893542, 0⟩),
  (⟨237243710619, 237243710619⟩, ⟨-238006527696, 0⟩, ⟨118240446771, -118240446771⟩),
  (⟨356246974467, 118240446771⟩, ⟨0, 0⟩, ⟨-762817077, -237243710619⟩),
  (⟨474487421238, 0⟩, ⟨-236480893542, 0⟩, ⟨-355484157390, -119003263848⟩),
  (⟨238006527696, 0⟩, ⟨118240446771, -118240446771⟩, ⟨-237243710619, -237243710619⟩),
  (⟨238006527696, 0⟩, ⟨-118240446771, 118240446771⟩, ⟨-237243710619, -237243710619⟩),
  (⟨474487421238, 0⟩, ⟨236480893542, 0⟩, ⟨-355484157390, -119003263848⟩),
  (⟨236480893542, 0⟩, ⟨355484157390, 119003263848⟩, ⟨-474487421238, 0⟩),
  (⟨0, 0⟩, ⟨762817077, 237243710619⟩, ⟨-356246974467, -118240446771⟩),
  (⟨-236480893542, 0⟩, ⟨355484157390, 119003263848⟩, ⟨-474487421238, 0⟩),
  (⟨118240446771, -118240446771⟩, ⟨237243710619, 237243710619⟩, ⟨-238006527696, 0⟩),
  (⟨-118240446771, 118240446771⟩, ⟨237243710619, 237243710619⟩, ⟨-238006527696, 0⟩),
  (⟨-118240446771, 118240446771⟩, ⟨237243710619, 237243710619⟩, ⟨238006527696, 0⟩),
  (⟨118240446771, -118240446771⟩, ⟨237243710619, 237243710619⟩, ⟨238006527696, 0⟩),
  (⟨-236480893542, 0⟩, ⟨355484157390, 119003263848⟩, ⟨474487421238, 0⟩),
  (⟨0, 0⟩, ⟨762817077, 237243710619⟩, ⟨356246974467, 118240446771⟩),
  (⟨236480893542, 0⟩, ⟨355484157390, 119003263848⟩, ⟨474487421238, 0⟩),
  (⟨-237243710619, -237243710619⟩, ⟨-238006527696, 0⟩, ⟨-118240446771, 118240446771⟩),
  (⟨-237243710619, -237243710619⟩, ⟨-238006527696, 0⟩, ⟨118240446771, -118240446771⟩),
  (⟨-355484157390, -119003263848⟩, ⟨-474487421238, 0⟩, ⟨-236480893542, 0⟩),
  (⟨-762817077, -237243710619⟩, ⟨-356246974467, -118240446771⟩, ⟨0, 0⟩),
  (⟨-355484157390, -119003263848⟩, ⟨-474487421238, 0⟩, ⟨236480893542, 0⟩),
  (⟨-429504000000, 0⟩, ⟨0, 0⟩, ⟨-214752000000, -214752000000⟩),
  (⟨-214752000000, -214752000000⟩, ⟨429504000000, 0⟩, ⟨0, 0⟩),
  (⟨-429504000000, 0⟩, ⟨0, 0⟩, ⟨214752000000, 214752000000⟩),
  (⟨0, 0⟩, ⟨-214752000000, -214752000000⟩, ⟨429504000000, 0⟩),
  (⟨0, 0⟩, ⟨-214752000000, -214752000000⟩, ⟨-429504000000, 0⟩),
  (⟨214752000000, 214752000000⟩, ⟨429504000000, 0⟩, ⟨0, 0⟩),
  (⟨-471672000000, 0⟩, ⟨-471672000000, 0⟩, ⟨-471672000000, 0⟩),
  (⟨0, 0⟩, ⟨235836000000, -235836000000⟩, ⟨-235836000000, -235836000000⟩),
  (⟨0, 0⟩, ⟨-235836000000, 235836000000⟩, ⟨-235836000000, -235836000000⟩),
  (⟨-471672000000, 0⟩, ⟨471672000000, 0⟩, ⟨-471672000000, 0⟩),
  (⟨-235836000000, -235836000000⟩, ⟨0, 0⟩, ⟨235836000000, -235836000000⟩),
  (⟨235836000000, -235836000000⟩, ⟨235836000000, 235836000000⟩, ⟨0, 0⟩),
  (⟨-471672000000, 0⟩, ⟨471672000000, 0⟩, ⟨471672000000, 0⟩),
  (⟨-235836000000, -235836000000⟩, ⟨0, 0⟩, ⟨-235836000000, 235836000000⟩),
  (⟨-471672000000, 0⟩, ⟨-471672000000, 0⟩, ⟨471672000000, 0⟩),
  (⟨235836000000, -235836000000⟩, ⟨-235836000000, -235836000000⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨-816960000000, 0⟩),
  (⟨204240000000, -204240000000⟩, ⟨408480000000, 0⟩, ⟨-204240000000, -204240000000⟩),
  (⟨-204240000000, -204240000000⟩, ⟨-204240000000, 204240000000⟩, ⟨-408480000000, 0⟩),
  (⟨-204240000000, -204240000000⟩, ⟨204240000000, -204240000000⟩, ⟨-408480000000, 0⟩),
  (⟨204240000000, -204240000000⟩, ⟨-408480000000, 0⟩, ⟨-204240000000, -204240000000⟩),
  (⟨-408480000000, 0⟩, ⟨204240000000, 204240000000⟩, ⟨204240000000, -204240000000⟩),
  (⟨-408480000000, 0⟩, ⟨204240000000, 204240000000⟩, ⟨-204240000000, 204240000000⟩),
  (⟨-204240000000, -204240000000⟩, ⟨-204240000000, 204240000000⟩, ⟨408480000000, 0⟩),
  (⟨-816960000000, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩),
  (⟨204240000000, -204240000000⟩, ⟨408480000000, 0⟩, ⟨204240000000, 204240000000⟩),
  (⟨204240000000, -204240000000⟩, ⟨-408480000000, 0⟩, ⟨204240000000, 204240000000⟩),
  (⟨-204240000000, -204240000000⟩, ⟨204240000000, -204240000000⟩, ⟨408480000000, 0⟩),
  (⟨0, 0⟩, ⟨-816960000000, 0⟩, ⟨0, 0⟩),
  (⟨-408480000000, 0⟩, ⟨-204240000000, -204240000000⟩, ⟨-204240000000, 204240000000⟩),
  (⟨-408480000000, 0⟩, ⟨-204240000000, -204240000000⟩, ⟨204240000000, -204240000000⟩),
  (⟨-474487421238, 0⟩, ⟨-236480893542, 0⟩, ⟨-355484157390, -119003263848⟩),
  (⟨-238006527696, 0⟩, ⟨118240446771, -118240446771⟩, ⟨-237243710619, -237243710619⟩),
  (⟨-238006527696, 0⟩, ⟨-118240446771, 118240446771⟩, ⟨-237243710619, -237243710619⟩),
  (⟨-474487421238, 0⟩, ⟨236480893542, 0⟩, ⟨-355484157390, -119003263848⟩),
  (⟨-356246974467, -118240446771⟩, ⟨0, 0⟩, ⟨-762817077, -237243710619⟩),
  (⟨-237243710619, -237243710619⟩, ⟨238006527696, 0⟩, ⟨118240446771, -118240446771⟩),
  (⟨-355484157390, -119003263848⟩, ⟨474487421238, 0⟩, ⟨-236480893542, 0⟩),
  (⟨-762817077, -237243710619⟩, ⟨356246974467, 118240446771⟩, ⟨0, 0⟩),
  (⟨-355484157390, -119003263848⟩, ⟨474487421238, 0⟩, ⟨236480893542, 0⟩),
  (⟨-237243710619, -237243710619⟩, ⟨238006527696, 0⟩, ⟨-118240446771, 118240446771⟩),
  (⟨-356246974467, -118240446771⟩, ⟨0, 0⟩, ⟨762817077, 237243710619⟩),
  (⟨-474487421238, 0⟩, ⟨236480893542, 0⟩, ⟨355484157390, 119003263848⟩),
  (⟨-238006527696, 0⟩, ⟨-118240446771, 118240446771⟩, ⟨237243710619, 237243710619⟩),
  (⟨-238006527696, 0⟩, ⟨118240446771, -118240446771⟩, ⟨237243710619, 237243710619⟩),
  (⟨-474487421238, 0⟩, ⟨-236480893542, 0⟩, ⟨355484157390, 119003263848⟩),
  (⟨-236480893542, 0⟩, ⟨-355484157390, -119003263848⟩, ⟨474487421238, 0⟩),
  (⟨0, 0⟩, ⟨-762817077, -237243710619⟩, ⟨356246974467, 118240446771⟩),
  (⟨236480893542, 0⟩, ⟨-355484157390, -119003263848⟩, ⟨474487421238, 0⟩),
  (⟨-118240446771, 118240446771⟩, ⟨-237243710619, -237243710619⟩, ⟨238006527696, 0⟩),
  (⟨118240446771, -118240446771⟩, ⟨-237243710619, -237243710619⟩, ⟨238006527696, 0⟩),
  (⟨118240446771, -118240446771⟩, ⟨-237243710619, -237243710619⟩, ⟨-238006527696, 0⟩),
  (⟨-118240446771, 118240446771⟩, ⟨-237243710619, -237243710619⟩, ⟨-238006527696, 0⟩),
  (⟨236480893542, 0⟩, ⟨-355484157390, -119003263848⟩, ⟨-474487421238, 0⟩),
  (⟨0, 0⟩, ⟨-762817077, -237243710619⟩, ⟨-356246974467, -118240446771⟩),
  (⟨-236480893542, 0⟩, ⟨-355484157390, -119003263848⟩, ⟨-474487421238, 0⟩),
  (⟨237243710619, 237243710619⟩, ⟨238006527696, 0⟩, ⟨118240446771, -118240446771⟩),
  (⟨237243710619, 237243710619⟩, ⟨238006527696, 0⟩, ⟨-118240446771, 118240446771⟩),
  (⟨355484157390, 119003263848⟩, ⟨474487421238, 0⟩, ⟨236480893542, 0⟩),
  (⟨762817077, 237243710619⟩, ⟨356246974467, 118240446771⟩, ⟨0, 0⟩),
  (⟨355484157390, 119003263848⟩, ⟨474487421238, 0⟩, ⟨-236480893542, 0⟩)
]

def q122Faces : List (Nat × Nat × Nat) := [
  (80, 71, 96),
  (80, 96, 92),
  (80, 92, 67),
  (94, 77, 93),
  (81, 92, 93),
  (81, 116, 67),
  (81, 67, 92),
  (13, 117, 24),
  (91, 67, 116),
  (56, 5, 60),
  (37, 18, 9),
  (37, 9, 21),
  (37, 1, 36),
  (37, 36, 18),
  (32, 16, 33),
  (22, 114, 12),
  (22, 12, 39),
  (110, 111, 89),
  (110, 64, 111),
  (109, 21, 9),
  (109, 9, 17),
  (109, 64, 110),
  (109, 110, 21),
  (58, 80, 67),
  (58, 67, 91),
  (57, 71, 80),
  (57, 85, 71),
  (57, 58, 5),
  (57, 80, 58),
  (57, 56, 85),
  (57, 5, 56),
  (44, 43, 77),
  (61, 93, 92),
  (61, 92, 96),
  (61, 94, 93),
  (23, 42, 41),
  (23, 41, 13),
  (23, 39, 12),
  (23, 12, 42),
  (115, 114, 65),
  (115, 65, 116),
  (115, 116, 81),
  (59, 60, 5),
  (59, 5, 58),
  (59, 58, 91),
  (112, 116, 65),
  (112, 91, 116),
  (63, 102, 106),
  (63, 106, 105),
  (100, 62, 101),
  (97, 62, 98),
  (97, 71, 85),
  (97, 85, 101),
  (97, 101, 62),
  (74, 101, 85),
  (74, 85, 56),
  (88, 106, 102),
  (88, 56, 60),
  (88, 60, 75),
  (88, 75, 106),
  (88, 102, 74),
  (88, 74, 56),
  (107, 111, 64),
  (7, 16, 32),
  (8, 17, 33),
  (8, 16, 105),
  (8, 33, 16),
  (118, 24, 117),
  (0, 32, 33),
  (0, 31, 32),
  (0, 35, 31),
  (38, 1, 37),
  (38, 37, 21),
  (38, 39, 1),
  (38, 22, 39),
  (2, 42, 43),
  (2, 41, 42),
  (2, 43, 44),
  (27, 13, 41),
  (27, 117, 13),
  (50, 46, 3),
  (49, 72, 28),
  (49, 28, 50),
  (49, 50, 3),
  (49, 82, 72),
  (49, 3, 48),
  (49, 48, 82),
  (47, 3, 46),
  (47, 48, 3),
  (95, 61, 96),
  (95, 94, 61),
  (40, 23, 13),
  (40, 13, 24),
  (40, 1, 39),
  (40, 39, 23),
  (40, 24, 36),
  (40, 36, 1),
  (68, 93, 77),
  (68, 77, 43),
  (68, 81, 93),
  (68, 115, 81),
  (25, 43, 42),
  (25, 114, 115),
  (25, 12, 114),
  (25, 42, 12),
  (25, 68, 43),
  (25, 115, 68),
  (76, 59, 91),
  (76, 91, 112),
  (76, 89, 111),
  (76, 112, 89),
  (84, 100, 101),
  (84, 74, 102),
  (84, 101, 74),
  (30, 119, 120),
  (30, 6, 119),
  (30, 55, 6),
  (4, 54, 55),
  (4, 53, 54),
  (20, 32, 31),
  (20, 55, 54),
  (20, 54, 7),
  (20, 7, 32),
  (20, 31, 6),
  (20, 6, 55),
  (90, 60, 59),
  (90, 111, 107),
  (90, 76, 111),
  (90, 59, 76),
  (90, 75, 60),
  (90, 107, 75),
  (86, 54, 53),
  (86, 7, 54),
  (108, 17, 8),
  (108, 64, 109),
  (108, 109, 17),
  (108, 107, 64),
  (10, 36, 24),
  (10, 24, 118),
  (10, 18, 36),
  (10, 35, 18),
  (19, 31, 35),
  (19, 118, 119),
  (19, 6, 31),
  (19, 119, 6),
  (19, 35, 10),
  (19, 10, 118),
  (66, 119, 118),
  (66, 120, 119),
  (66, 118, 117),
  (34, 18, 35),
  (34, 35, 0),
  (34, 9, 18),
  (34, 17, 9),
  (34, 33, 17),
  (34, 0, 33),
  (11, 110, 89),
  (11, 22, 38),
  (11, 21, 110),
  (11, 38, 21),
  (26, 46, 14),
  (26, 47, 46),
  (45, 41, 2),
  (45, 27, 41),
  (45, 14, 27),
  (45, 26, 14),
  (45, 2, 44),
  (45, 44, 26),
  (69, 77, 94),
  (69, 44, 77),
  (69, 26, 44),
  (69, 47, 26),
  (70, 82, 48),
  (70, 98, 82),
  (79, 97, 98),
  (79, 95, 96),
  (79, 96, 71),
  (79, 71, 97),
  (79, 98, 70),
  (79, 70, 95),
  (78, 48, 47),
  (78, 94, 95),
  (78, 69, 94),
  (78, 47, 69),
  (78, 70, 48),
  (78, 95, 70),
  (99, 83, 72),
  (99, 72, 82),
  (99, 62, 100),
  (99, 100, 83),
  (99, 98, 62),
  (99, 82, 98),
  (15, 50, 28),
  (15, 30, 120),
  (52, 83, 53),
  (52, 53, 4),
  (52, 72, 83),
  (52, 28, 72),
  (104, 7, 86),
  (104, 16, 7),
  (104, 105, 16),
  (104, 63, 105),
  (103, 102, 63),
  (103, 84, 102),
  (103, 63, 104),
  (103, 104, 86),
  (87, 8, 105),
  (87, 108, 8),
  (87, 105, 106),
  (87, 107, 108),
  (87, 106, 75),
  (87, 75, 107),
  (29, 14, 46),
  (29, 46, 50),
  (29, 15, 120),
  (29, 50, 15),
  (121, 27, 14),
  (121, 14, 29),
  (121, 117, 27),
  (121, 66, 117),
  (121, 120, 66),
  (121, 29, 120),
  (113, 22, 11),
  (113, 65, 114),
  (113, 114, 22),
  (113, 11, 89),
  (113, 89, 112),
  (113, 112, 65),
  (51, 30, 15),
  (51, 55, 30),
  (51, 4, 55),
  (51, 15, 28),
  (51, 28, 52),
  (51, 52, 4),
  (73, 100, 84),
  (73, 84, 103),
  (73, 53, 83),
  (73, 83, 100),
  (73, 86, 53),
  (73, 103, 86)
]

def getVert (i : Nat) : Vec3Z5 := q122Verts.getD i (0, 0, 0)

def checkFaceBallContainment (f : Nat × Nat × Nat) : Bool :=
  let p0 := getVert f.1
  let p1 := getVert f.2.1
  let p2 := getVert f.2.2
  let fn := vcrossZ5 (vsubZ5 p1 p0) (vsubZ5 p2 p0)
  let d  := vdotZ5 fn p0
  -- Scaled by D_Q: true offset is d / D_Q^3, true normal is fn / D_Q^2,
  -- so (d / D_Q^3)^2 > ||fn / D_Q^2||^2  <=>  d^2 > D_Q^2 * ||fn||^2!
  d.isPosBool && (d * d - D_Q122_sq * vdotZ5 fn fn).isPosBool

def checkFaceSupporting (f : Nat × Nat × Nat) : Bool :=
  let p0 := getVert f.1
  let p1 := getVert f.2.1
  let p2 := getVert f.2.2
  let fn := vcrossZ5 (vsubZ5 p1 p0) (vsubZ5 p2 p0)
  let d  := vdotZ5 fn p0
  q122Verts.all (fun qa => (d - vdotZ5 fn qa).isNonnegBool)

def checkFaceScaledBallContainment (f : Nat × Nat × Nat) : Bool :=
  let p0 := getVert f.1
  let p1 := getVert f.2.1
  let p2 := getVert f.2.2
  let fn := vcrossZ5 (vsubZ5 p1 p0) (vsubZ5 p2 p0)
  let d  := vdotZ5 fn p0
  -- (d / D_Q^3)^2 > (31251 / 31250)^2 * ||fn / D_Q^2||^2  <=>  31250^2 * d^2 > 31251^2 * D_Q^2 * ||fn||^2
  d.isPosBool && (S_DEN_SQ * (d * d) - S_NUM_SQ_DQ_SQ * vdotZ5 fn fn).isPosBool

def checkAllFacesBall : Bool :=
  q122Faces.all checkFaceBallContainment

def checkAllFacesScaledBall : Bool :=
  q122Faces.all checkFaceScaledBallContainment

def checkAllFacesSupporting : Bool :=
  q122Faces.all checkFaceSupporting

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- Verify all 240 faces satisfy `d_F > 0` and `d_F² > D_Q² · ‖f_F‖²` (`B³ ⊂ int(H_F)`). -/
theorem q122_all_240_faces_contain_ball : checkAllFacesBall = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- Verify all 240 faces satisfy strengthened inradius `d_F² > (1000032/1000000)² · D_Q² · ‖f_F‖²`. -/
theorem q122_all_240_faces_contain_scaled_ball : checkAllFacesScaledBall = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- Verify all 240 faces are supporting half-spaces (`f_F · q_a ≤ d_F` for all 122 vertices `q_a`). -/
theorem q122_all_240_faces_supporting : checkAllFacesSupporting = true := by decide

/-- Verify antipodal pairing `q_{i+61} = -q_i` for all `i ∈ {0..60}`. -/
def checkAntipodal : Bool :=
  (List.range 61).all fun i =>
    let v := getVert i; let w := getVert (i + 61)
    decide (v.1 + w.1 = 0) && decide (v.2.1 + w.2.1 = 0) && decide (v.2.2 + w.2.2 = 0)

set_option maxRecDepth 20000 in
theorem q122_antipodal : checkAntipodal = true := by decide

set_option maxRecDepth 20000 in
/-- Exact vertex and facet counts `V = 122`, `F = 240 = 2V - 4`. -/
theorem q122_counts : q122Verts.length = 122 ∧ q122Faces.length = 240 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- All 122 vertices of `Q_122` are pairwise distinct. -/
theorem q122_all_verts_distinct : checkAllDistinct q122Verts = true := by decide

/-- Verify each face has valid distinct vertex indices in `[0, 121]` and EXACTLY 3 vertices
    lying on the supporting facet plane (the remaining 119 lie strictly inside). -/
def checkFaceExactThreeIncident (f : Nat × Nat × Nat) : Bool :=
  let i0 := f.1; let i1 := f.2.1; let i2 := f.2.2
  let validIdx := decide (i0 < 122) && decide (i1 < 122) && decide (i2 < 122) &&
    decide (i0 ≠ i1) && decide (i1 ≠ i2) && decide (i2 ≠ i0)
  let p0 := getVert i0; let p1 := getVert i1; let p2 := getVert i2
  let fn := vcrossZ5 (vsubZ5 p1 p0) (vsubZ5 p2 p0)
  let d  := vdotZ5 fn p0
  let inc := q122Verts.countP (fun qa => decide (d - vdotZ5 fn qa = 0))
  validIdx && decide (inc = 3)

def checkAllFacesExactThreeIncident : Bool :=
  q122Faces.all checkFaceExactThreeIncident

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- All 240 facets are strictly simplicial triangles (exactly 3 incident vertices each). -/
theorem q122_all_240_faces_exact_three_incident :
    checkAllFacesExactThreeIncident = true := by decide

/-- Helper counting how many of the 240 oriented faces contain the directed edge `(u, v)`. -/
def countDirEdge (u v : Nat) : Nat :=
  q122Faces.countP (fun f =>
    (f.1 == u && f.2.1 == v) || (f.2.1 == u && f.2.2 == v) || (f.2.2 == u && f.1 == v))

/-- Verify closed oriented simplicial manifold boundary: all 122 vertices are covered, every one
    of the 720 directed edges appears exactly once (no duplicate edges or duplicate faces), and
    every directed edge `(u, v)` has its opposite `(v, u)` appearing exactly once (360 undirected
    edges, Euler characteristic `V - E + F = 122 - 360 + 240 = 2`, `F = 2V - 4`). -/
def checkClosedOrientedSurface : Bool :=
  let allVertsCovered := (List.range 122).all (fun v =>
    q122Faces.any (fun f => f.1 == v || f.2.1 == v || f.2.2 == v))
  let allEdgesClosed := q122Faces.all (fun f =>
    (countDirEdge f.1 f.2.1 == 1) && (countDirEdge f.2.1 f.1 == 1) &&
    (countDirEdge f.2.1 f.2.2 == 1) && (countDirEdge f.2.2 f.2.1 == 1) &&
    (countDirEdge f.2.2 f.1 == 1) && (countDirEdge f.1 f.2.2 == 1))
  allVertsCovered && allEdgesClosed

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- Euler-tight closed oriented boundary verification for `Q_122` inside the Lean 4 kernel. -/
theorem q122_closed_oriented_surface : checkClosedOrientedSurface = true := by decide

/-- Cauchy-Schwarz geometric soundness: if `d > 0` and `d² > ‖f‖²`, then `f · x < d` for every `x ∈ B³`. -/
theorem halfspace_contains_unit_ball (f x : Fin 3 → ℝ) (d : ℝ)
    (hd : 0 < d)
    (hball : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1)
    (hdist : f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 < d ^ 2) :
    f 0 * x 0 + f 1 * x 1 + f 2 * x 2 < d := by
  have hcs : (f 0 * x 0 + f 1 * x 1 + f 2 * x 2) ^ 2 ≤
      (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    have hlag : (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
        (f 0 * x 0 + f 1 * x 1 + f 2 * x 2) ^ 2 =
        (f 0 * x 1 - f 1 * x 0) ^ 2 + (f 0 * x 2 - f 2 * x 0) ^ 2 + (f 1 * x 2 - f 2 * x 1) ^ 2 := by ring
    nlinarith [sq_nonneg (f 0 * x 1 - f 1 * x 0), sq_nonneg (f 0 * x 2 - f 2 * x 0),
               sq_nonneg (f 1 * x 2 - f 2 * x 1)]
  have hfn : 0 ≤ f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 := by positivity
  have hlt : (f 0 * x 0 + f 1 * x 1 + f 2 * x 2) ^ 2 < d ^ 2 := by nlinarith
  nlinarith [sq_nonneg (d - (f 0 * x 0 + f 1 * x 1 + f 2 * x 2))]

/-- Scaled Cauchy-Schwarz soundness: if `d > 0` and `s² ‖f‖² < d²`, then `f · (s x) < d` for every `x ∈ B³`. -/
theorem halfspace_contains_scaled_ball (f x : Fin 3 → ℝ) (d s : ℝ)
    (hd : 0 < d)
    (hball : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1)
    (hdist : s ^ 2 * (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) < d ^ 2) :
    f 0 * (s * x 0) + f 1 * (s * x 1) + f 2 * (s * x 2) < d := by
  have hsf : (s * f 0) ^ 2 + (s * f 1) ^ 2 + (s * f 2) ^ 2 < d ^ 2 := by linarith
  have h := halfspace_contains_unit_ball (fun i => s * f i) x d hd hball hsf
  linarith

/-- Scaled Finite-Vertex Polytope Reduction Theorem (Post-Processing Soundness with Proper Kernels):
    Given physical qubit POVMs `(α, n)` and `(β, m)` (nonnegative, normalized, centered) whose
    scaled Bloch vectors `s · n_i`, `s · m_j` possess convex decompositions into auxiliary vertices
    `q_1, ..., q_M` (`μ_{i,a} ≥ 0`, `∑_a μ_{i,a} = 1`, `∑_a μ_{i,a} q_a = s · n_i`, and likewise `ν`):
    1. `α̃_a = ∑_i α_i μ_{i,a}` and `β̃_b = ∑_j β_j ν_{j,b}` lie in the centered polytope `𝒫_Q`
       (`≥ 0`, sum to `1`, zero first moment `∑ α̃_a q_a = 0`).
    2. The post-processing kernels `K_A(i | a) = (if α̃_a = 0 then α_i else α_i μ_{i,a} / α̃_a)` and
       `K_B(j | b) = (if β̃_b = 0 then β_j else β_j ν_{j,b} / β̃_b)` are valid normalized conditional
       probability distributions on EVERY column (including zero-weight columns!).
    3. Applying `K_A ⊗ K_B` to `P_vert a b = α̃_a β̃_b (1 - v (q_a · q_b))` reproduces the EXACT
       Werner singlet probabilities at boosted visibility `v · s²`! -/
theorem scaled_finite_vertex_povm_reduction
    {kA kB M : ℕ} (v s : ℝ)
    (q : Fin M → Fin 3 → ℝ)
    (α : Fin kA → ℝ) (n : Fin kA → Fin 3 → ℝ)
    (β : Fin kB → ℝ) (m : Fin kB → Fin 3 → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ j, 0 ≤ β j)
    (hα_sum : ∑ i : Fin kA, α i = 1) (hβ_sum : ∑ j : Fin kB, β j = 1)
    (hα_cent : ∀ d : Fin 3, ∑ i : Fin kA, α i * n i d = 0)
    (hβ_cent : ∀ d : Fin 3, ∑ j : Fin kB, β j * m j d = 0)
    (μ : Fin kA → Fin M → ℝ) (ν : Fin kB → Fin M → ℝ)
    (hμ_nn : ∀ i a, 0 ≤ μ i a) (hν_nn : ∀ j b, 0 ≤ ν j b)
    (hμ_sum : ∀ i, ∑ a : Fin M, μ i a = 1)
    (hν_sum : ∀ j, ∑ b : Fin M, ν j b = 1)
    (hμ_vec : ∀ i d, ∑ a : Fin M, μ i a * q a d = s * n i d)
    (hν_vec : ∀ j d, ∑ b : Fin M, ν j b * q b d = s * m j d)
    (P_vert : Fin M → Fin M → ℝ)
    (hP_vert : ∀ a b,
      P_vert a b = (∑ i : Fin kA, α i * μ i a) * (∑ j : Fin kB, β j * ν j b) *
                   (1 - v * ∑ d : Fin 3, q a d * q b d)) :
    let αt : Fin M → ℝ := fun a => ∑ i : Fin kA, α i * μ i a
    let βt : Fin M → ℝ := fun b => ∑ j : Fin kB, β j * ν j b
    let KA : Fin kA → Fin M → ℝ := fun i a => if αt a = 0 then α i else α i * μ i a / αt a
    let KB : Fin kB → Fin M → ℝ := fun j b => if βt b = 0 then β j else β j * ν j b / βt b
    -- (1) α̃ ∈ 𝒫_Q:
    ((∀ a, 0 ≤ αt a) ∧ (∑ a : Fin M, αt a = 1) ∧ (∀ d : Fin 3, ∑ a : Fin M, αt a * q a d = 0)) ∧
    -- (2) β̃ ∈ 𝒫_Q:
    ((∀ b, 0 ≤ βt b) ∧ (∑ b : Fin M, βt b = 1) ∧ (∀ d : Fin 3, ∑ b : Fin M, βt b * q b d = 0)) ∧
    -- (3) Valid normalized conditional kernels on ALL columns (including α̃_a = 0, β̃_b = 0):
    ((∀ i a, 0 ≤ KA i a) ∧ (∀ a, ∑ i : Fin kA, KA i a = 1)) ∧
    ((∀ j b, 0 ≤ KB j b) ∧ (∀ b, ∑ j : Fin kB, KB j b = 1)) ∧
    -- (4) Exact Werner singlet reproduction at boosted visibility v * s²:
    (∀ i j,
      ∑ a : Fin M, ∑ b : Fin M, KA i a * KB j b * P_vert a b =
      α i * β j * (1 - (v * s ^ 2) * ∑ d : Fin 3, n i d * m j d)) := by
  intro αt βt KA KB
  have hαt_nn : ∀ a, 0 ≤ αt a := fun a =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (hα_nn i) (hμ_nn i a))
  have hβt_nn : ∀ b, 0 ≤ βt b := fun b =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (hβ_nn j) (hν_nn j b))
  have hαt_sum : ∑ a : Fin M, αt a = 1 := by
    dsimp only [αt]; rw [Finset.sum_comm]
    have : ∀ i, ∑ a : Fin M, α i * μ i a = α i := fun i => by
      rw [← Finset.mul_sum, hμ_sum i, mul_one]
    simp_rw [this]; exact hα_sum
  have hβt_sum : ∑ b : Fin M, βt b = 1 := by
    dsimp only [βt]; rw [Finset.sum_comm]
    have : ∀ j, ∑ b : Fin M, β j * ν j b = β j := fun j => by
      rw [← Finset.mul_sum, hν_sum j, mul_one]
    simp_rw [this]; exact hβ_sum
  have hαt_cent : ∀ d : Fin 3, ∑ a : Fin M, αt a * q a d = 0 := by
    intro d; dsimp only [αt]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have h1 : ∀ i, ∑ a : Fin M, α i * μ i a * q a d = s * (α i * n i d) := fun i => by
      have : ∀ a, α i * μ i a * q a d = α i * (μ i a * q a d) := fun a => by ring
      simp_rw [this, ← Finset.mul_sum, hμ_vec i d]; ring
    simp_rw [h1, ← Finset.mul_sum, hα_cent d, mul_zero]
  have hβt_cent : ∀ d : Fin 3, ∑ b : Fin M, βt b * q b d = 0 := by
    intro d; dsimp only [βt]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    have h1 : ∀ j, ∑ b : Fin M, β j * ν j b * q b d = s * (β j * m j d) := fun j => by
      have : ∀ b, β j * ν j b * q b d = β j * (ν j b * q b d) := fun b => by ring
      simp_rw [this, ← Finset.mul_sum, hν_vec j d]; ring
    simp_rw [h1, ← Finset.mul_sum, hβ_cent d, mul_zero]
  have hα0 : ∀ i a, αt a = 0 → α i * μ i a = 0 := by
    intro i a ha
    have hmem : i ∈ (Finset.univ : Finset (Fin kA)) := Finset.mem_univ i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => mul_nonneg (hα_nn i') (hμ_nn i' a))).mp ha i hmem
  have hβ0 : ∀ j b, βt b = 0 → β j * ν j b = 0 := by
    intro j b hb
    have hmem : j ∈ (Finset.univ : Finset (Fin kB)) := Finset.mem_univ j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => mul_nonneg (hβ_nn j') (hν_nn j' b))).mp hb j hmem
  refine ⟨⟨hαt_nn, hαt_sum, hαt_cent⟩, ⟨hβt_nn, hβt_sum, hβt_cent⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i a; dsimp only [KA]
    split_ifs
    · exact hα_nn i
    · exact div_nonneg (mul_nonneg (hα_nn i) (hμ_nn i a)) (hαt_nn a)
  · intro a; dsimp only [KA]
    by_cases ha : αt a = 0
    · simp only [ha, ↓reduceIte]; exact hα_sum
    · simp only [ha, ↓reduceIte]; rw [← Finset.sum_div]; exact div_self ha
  · intro j b; dsimp only [KB]
    split_ifs
    · exact hβ_nn j
    · exact div_nonneg (mul_nonneg (hβ_nn j) (hν_nn j b)) (hβt_nn b)
  · intro b; dsimp only [KB]
    by_cases hb : βt b = 0
    · simp only [hb, ↓reduceIte]; exact hβ_sum
    · simp only [hb, ↓reduceIte]; rw [← Finset.sum_div]; exact div_self hb
  · intro i j
    have hterm : ∀ a b : Fin M,
        KA i a * KB j b * P_vert a b =
        (α i * μ i a) * (β j * ν j b) * (1 - v * ∑ d : Fin 3, q a d * q b d) := by
      intro a b
      rw [hP_vert a b]
      change KA i a * KB j b * (αt a * βt b * (1 - v * ∑ d : Fin 3, q a d * q b d)) = _
      dsimp only [KA, KB]
      by_cases ha : αt a = 0
      · simp [ha, hα0 i a ha]
      · by_cases hb : βt b = 0
        · simp [hb, hβ0 j b hb]
        · simp only [ha, hb, ↓reduceIte]
          field_simp
    simp_rw [hterm]
    have h1 : ∑ a : Fin M, ∑ b : Fin M, (α i * μ i a) * (β j * ν j b) * 1 = α i * β j := by
      have : ∀ a, ∑ b : Fin M, (α i * μ i a) * (β j * ν j b) * 1 = α i * μ i a * β j * ∑ b : Fin M, ν j b := by
        intro a; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      simp_rw [this, hν_sum, mul_one]
      have : ∑ a : Fin M, α i * μ i a * β j = α i * β j * ∑ a : Fin M, μ i a := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      rw [this, hμ_sum, mul_one]
    have h2 : ∑ a : Fin M, ∑ b : Fin M, (α i * μ i a) * (β j * ν j b) * (v * ∑ d : Fin 3, q a d * q b d) =
        α i * β j * ((v * s ^ 2) * ∑ d : Fin 3, n i d * m j d) := by
      have hstep : ∀ a b, (α i * μ i a) * (β j * ν j b) * (v * ∑ d : Fin 3, q a d * q b d) =
          ∑ d : Fin 3, α i * β j * v * ((μ i a * q a d) * (ν j b * q b d)) := by
        intro a b; rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      have hswap : ∀ b : Fin M, ∑ a : Fin M, ∑ d : Fin 3, α i * β j * v * ((μ i a * q a d) * (ν j b * q b d)) =
          ∑ d : Fin 3, ∑ a : Fin M, α i * β j * v * ((μ i a * q a d) * (ν j b * q b d)) := fun _ => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      have hinner : ∀ d : Fin 3,
          ∑ b : Fin M, ∑ a : Fin M, α i * β j * v * ((μ i a * q a d) * (ν j b * q b d)) =
          α i * β j * (v * s ^ 2) * (n i d * m j d) := by
        intro d
        have ha_f : ∀ b : Fin M, ∑ a : Fin M, α i * β j * v * ((μ i a * q a d) * (ν j b * q b d)) =
            α i * β j * v * (ν j b * q b d) * ∑ a : Fin M, μ i a * q a d := by
          intro b; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
        simp_rw [ha_f, hμ_vec i d]
        have hb_f : ∑ b : Fin M, α i * β j * v * (ν j b * q b d) * (s * n i d) =
            α i * β j * v * (s * n i d) * ∑ b : Fin M, ν j b * q b d := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
        rw [hb_f, hν_vec j d]; ring
      simp_rw [hinner]
      rw [← Finset.mul_sum]; ring
    have hsplit : ∀ a b : Fin M,
        (α i * μ i a) * (β j * ν j b) * (1 - v * ∑ d : Fin 3, q a d * q b d) =
        (α i * μ i a) * (β j * ν j b) * 1 - (α i * μ i a) * (β j * ν j b) * (v * ∑ d : Fin 3, q a d * q b d) := by
      intro a b; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    rw [h1, h2]; ring

/-- Convex-Combination Lift from Extreme Points of `𝒫_Q` to All of `𝒫_Q`:
    If a fixed finite LHV model `(Fin N, w)` reproduces the vertex target
    `eA u a * eB v b * (1 - vQ * (q a · q b))` for every pair of extreme points `(eA u, eB v)`,
    then party-local convex mixing of Alice's and Bob's responses produces valid normalized
    nonnegative distributions reproducing the exact target on all convex combinations `α̃, β̃ ∈ 𝒫_Q`. -/
theorem convex_combination_lhv_lift
    {N M EA EB : ℕ} (vQ : ℝ) (q : Fin M → Fin 3 → ℝ)
    (w : Fin N → ℝ)
    (eA : Fin EA → Fin M → ℝ) (eB : Fin EB → Fin M → ℝ)
    (pA : Fin EA → Fin M → Fin N → ℝ) (pB : Fin EB → Fin M → Fin N → ℝ)
    (hpA_nn : ∀ u a t, 0 ≤ pA u a t) (hpA_sum : ∀ u t, ∑ a : Fin M, pA u a t = 1)
    (hpB_nn : ∀ v b t, 0 ≤ pB v b t) (hpB_sum : ∀ v t, ∑ b : Fin M, pB v b t = 1)
    (hLhv : ∀ u v a b,
      ∑ t : Fin N, w t * pA u a t * pB v b t =
        eA u a * eB v b * (1 - vQ * ∑ d : Fin 3, q a d * q b d))
    (cA : Fin EA → ℝ) (hcA_nn : ∀ u, 0 ≤ cA u) (hcA_sum : ∑ u : Fin EA, cA u = 1)
    (cB : Fin EB → ℝ) (hcB_nn : ∀ v, 0 ≤ cB v) (hcB_sum : ∑ v : Fin EB, cB v = 1) :
    let αt : Fin M → ℝ := fun a => ∑ u : Fin EA, cA u * eA u a
    let βt : Fin M → ℝ := fun b => ∑ v : Fin EB, cB v * eB v b
    let pAmix : Fin M → Fin N → ℝ := fun a t => ∑ u : Fin EA, cA u * pA u a t
    let pBmix : Fin M → Fin N → ℝ := fun b t => ∑ v : Fin EB, cB v * pB v b t
    ((∀ a t, 0 ≤ pAmix a t) ∧ (∀ t, ∑ a : Fin M, pAmix a t = 1)) ∧
    ((∀ b t, 0 ≤ pBmix b t) ∧ (∀ t, ∑ b : Fin M, pBmix b t = 1)) ∧
    (∀ a b,
      ∑ t : Fin N, w t * pAmix a t * pBmix b t =
        αt a * βt b * (1 - vQ * ∑ d : Fin 3, q a d * q b d)) := by
  intro αt βt pAmix pBmix
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro a t
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (hcA_nn u) (hpA_nn u a t))
  · intro t; dsimp only [pAmix]
    rw [Finset.sum_comm]
    have h1 : ∀ u, ∑ a : Fin M, cA u * pA u a t = cA u := fun u => by
      rw [← Finset.mul_sum, hpA_sum u t, mul_one]
    simp_rw [h1]; exact hcA_sum
  · intro b t
    exact Finset.sum_nonneg (fun v _ => mul_nonneg (hcB_nn v) (hpB_nn v b t))
  · intro t; dsimp only [pBmix]
    rw [Finset.sum_comm]
    have h1 : ∀ v, ∑ b : Fin M, cB v * pB v b t = cB v := fun v => by
      rw [← Finset.mul_sum, hpB_sum v t, mul_one]
    simp_rw [h1]; exact hcB_sum
  · intro a b; dsimp only [pAmix, pBmix, αt, βt]
    have hexp : ∀ t : Fin N,
        w t * (∑ u : Fin EA, cA u * pA u a t) * (∑ v : Fin EB, cB v * pB v b t) =
        ∑ u : Fin EA, ∑ v : Fin EB, (cA u * cB v) * (w t * pA u a t * pB v b t) := by
      intro t
      have hA : w t * (∑ u : Fin EA, cA u * pA u a t) = ∑ u : Fin EA, w t * (cA u * pA u a t) :=
        Finset.mul_sum _ _ _
      rw [hA, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ u : Fin EA,
        ∑ t : Fin N, ∑ v : Fin EB, (cA u * cB v) * (w t * pA u a t * pB v b t) =
        ∑ v : Fin EB, (cA u * cB v) * (∑ t : Fin N, w t * pA u a t * pB v b t) := by
      intro u; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _; rw [← Finset.mul_sum]
    simp_rw [hswap, hLhv]
    set F : ℝ := 1 - vQ * ∑ d : Fin 3, q a d * q b d
    have hR : (∑ u : Fin EA, cA u * eA u a) * (∑ v : Fin EB, cB v * eB v b) * F =
        ∑ u : Fin EA, ∑ v : Fin EB, (cA u * cB v) * (eA u a * eB v b * F) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro v _; ring
    exact hR.symm

/-- End-to-End Scaled LHV Post-Processing Lift to Arbitrary Finite-Outcome Qubit POVMs:
    Given any finite-outcome qubit POVMs `(kA, α, n)` and `(kB, β, m)` whose scaled Bloch
    vectors `s · n_i`, `s · m_j` lie in `conv(q)` via convex weights `μ, ν`, and any finite LHV
    model `(Fin N, w, pAv, pBv)` reproducing the induced vertex table on `𝒫_Q` at `vQ`, the
    locally post-processed responses `pA_phys i t = ∑_a KA i a * pAv a t` and
    `pB_phys j t = ∑_b KB j b * pBv b t` are valid probability distributions reproducing the
    exact Werner correlations at boosted visibility `vQ * s²`. -/
theorem scaled_lhv_postprocessing_arbitrary_povm
    {N kA kB M : ℕ} (vQ s : ℝ)
    (q : Fin M → Fin 3 → ℝ)
    (w : Fin N → ℝ)
    (α : Fin kA → ℝ) (n : Fin kA → Fin 3 → ℝ)
    (β : Fin kB → ℝ) (m : Fin kB → Fin 3 → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ j, 0 ≤ β j)
    (hα_sum : ∑ i : Fin kA, α i = 1) (hβ_sum : ∑ j : Fin kB, β j = 1)
    (hα_cent : ∀ d : Fin 3, ∑ i : Fin kA, α i * n i d = 0)
    (hβ_cent : ∀ d : Fin 3, ∑ j : Fin kB, β j * m j d = 0)
    (μ : Fin kA → Fin M → ℝ) (ν : Fin kB → Fin M → ℝ)
    (hμ_nn : ∀ i a, 0 ≤ μ i a) (hν_nn : ∀ j b, 0 ≤ ν j b)
    (hμ_sum : ∀ i, ∑ a : Fin M, μ i a = 1) (hν_sum : ∀ j, ∑ b : Fin M, ν j b = 1)
    (hμ_vec : ∀ i d, ∑ a : Fin M, μ i a * q a d = s * n i d)
    (hν_vec : ∀ j d, ∑ b : Fin M, ν j b * q b d = s * m j d)
    (pAv : Fin M → Fin N → ℝ) (pBv : Fin M → Fin N → ℝ)
    (hpAv_nn : ∀ a t, 0 ≤ pAv a t) (hpAv_sum : ∀ t, ∑ a : Fin M, pAv a t = 1)
    (hpBv_nn : ∀ b t, 0 ≤ pBv b t) (hpBv_sum : ∀ t, ∑ b : Fin M, pBv b t = 1)
    (hLhv_vert : ∀ a b,
      ∑ t : Fin N, w t * pAv a t * pBv b t =
        (∑ i : Fin kA, α i * μ i a) * (∑ j : Fin kB, β j * ν j b) *
          (1 - vQ * ∑ d : Fin 3, q a d * q b d)) :
    let αt : Fin M → ℝ := fun a => ∑ i : Fin kA, α i * μ i a
    let βt : Fin M → ℝ := fun b => ∑ j : Fin kB, β j * ν j b
    let KA : Fin kA → Fin M → ℝ := fun i a => if αt a = 0 then α i else α i * μ i a / αt a
    let KB : Fin kB → Fin M → ℝ := fun j b => if βt b = 0 then β j else β j * ν j b / βt b
    let pA_phys : Fin kA → Fin N → ℝ := fun i t => ∑ a : Fin M, KA i a * pAv a t
    let pB_phys : Fin kB → Fin N → ℝ := fun j t => ∑ b : Fin M, KB j b * pBv b t
    ((∀ i t, 0 ≤ pA_phys i t) ∧ (∀ t, ∑ i : Fin kA, pA_phys i t = 1)) ∧
    ((∀ j t, 0 ≤ pB_phys j t) ∧ (∀ t, ∑ j : Fin kB, pB_phys j t = 1)) ∧
    (∀ i j,
      ∑ t : Fin N, w t * pA_phys i t * pB_phys j t =
        α i * β j * (1 - (vQ * s ^ 2) * ∑ d : Fin 3, n i d * m j d)) := by
  intro αt βt KA KB pA_phys pB_phys
  have hRed := scaled_finite_vertex_povm_reduction vQ s q α n β m
    hα_nn hβ_nn hα_sum hβ_sum hα_cent hβ_cent μ ν hμ_nn hν_nn hμ_sum hν_sum hμ_vec hν_vec
    (fun a b => ∑ t : Fin N, w t * pAv a t * pBv b t) hLhv_vert
  obtain ⟨_, _, ⟨hKA_nn, hKA_sum⟩, ⟨hKB_nn, hKB_sum⟩, hRep⟩ := hRed
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i t
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hKA_nn i a) (hpAv_nn a t))
  · intro t; dsimp only [pA_phys]
    rw [Finset.sum_comm]
    have h1 : ∀ a, ∑ i : Fin kA, KA i a * pAv a t = pAv a t := fun a => by
      rw [← Finset.sum_mul, hKA_sum a, one_mul]
    simp_rw [h1]; exact hpAv_sum t
  · intro j t
    exact Finset.sum_nonneg (fun b _ => mul_nonneg (hKB_nn j b) (hpBv_nn b t))
  · intro t; dsimp only [pB_phys]
    rw [Finset.sum_comm]
    have h1 : ∀ b, ∑ j : Fin kB, KB j b * pBv b t = pBv b t := fun b => by
      rw [← Finset.sum_mul, hKB_sum b, one_mul]
    simp_rw [h1]; exact hpBv_sum t
  · intro i j; dsimp only [pA_phys, pB_phys]
    have hexp : ∀ t : Fin N,
        w t * (∑ a : Fin M, KA i a * pAv a t) * (∑ b : Fin M, KB j b * pBv b t) =
        ∑ a : Fin M, ∑ b : Fin M, (KA i a * KB j b) * (w t * pAv a t * pBv b t) := by
      intro t
      have hA : w t * (∑ a : Fin M, KA i a * pAv a t) = ∑ a : Fin M, w t * (KA i a * pAv a t) :=
        Finset.mul_sum _ _ _
      rw [hA, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ a : Fin M,
        ∑ t : Fin N, ∑ b : Fin M, (KA i a * KB j b) * (w t * pAv a t * pBv b t) =
        ∑ b : Fin M, KA i a * KB j b * (∑ t : Fin N, w t * pAv a t * pBv b t) := by
      intro a; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _; rw [← Finset.mul_sum]
    simp_rw [hswap]
    exact hRep i j

/-- White-Noise Monotonicity of Finite LHV Models:
    If a finite LHV model `(Fin N, w, pA, pB)` reproduces Werner correlations at visibility `v_hi > 0`,
    then adjoining one product white-noise state yields a valid finite LHV model on `Fin (N + 1)`
    reproducing every visibility `0 ≤ v ≤ v_hi`. -/
theorem werner_lhv_white_noise_mix
    {N kA kB : ℕ} (v v_hi : ℝ)
    (hv_nn : 0 ≤ v) (hv_le : v ≤ v_hi) (hv_hi_pos : 0 < v_hi)
    (w : Fin N → ℝ) (hw_nn : ∀ t, 0 ≤ w t) (hw_sum : ∑ t : Fin N, w t = 1)
    (α : Fin kA → ℝ) (β : Fin kB → ℝ)
    (hα_nn : ∀ i, 0 ≤ α i) (hβ_nn : ∀ j, 0 ≤ β j)
    (hα_sum : ∑ i : Fin kA, α i = 1) (hβ_sum : ∑ j : Fin kB, β j = 1)
    (pA : Fin kA → Fin N → ℝ) (pB : Fin kB → Fin N → ℝ)
    (hpA_nn : ∀ i t, 0 ≤ pA i t) (hpA_sum : ∀ t, ∑ i : Fin kA, pA i t = 1)
    (hpB_nn : ∀ j t, 0 ≤ pB j t) (hpB_sum : ∀ t, ∑ j : Fin kB, pB j t = 1)
    (dot_nm : Fin kA → Fin kB → ℝ)
    (hLhv : ∀ i j, ∑ t : Fin N, w t * pA i t * pB j t = α i * β j * (1 - v_hi * dot_nm i j)) :
    let lam : ℝ := v / v_hi
    let w_ext : Fin (N + 1) → ℝ := fun t => if h : t.val < N then lam * w ⟨t.val, h⟩ else 1 - lam
    let pA_ext : Fin kA → Fin (N + 1) → ℝ := fun i t => if h : t.val < N then pA i ⟨t.val, h⟩ else α i
    let pB_ext : Fin kB → Fin (N + 1) → ℝ := fun j t => if h : t.val < N then pB j ⟨t.val, h⟩ else β j
    ((∀ t, 0 ≤ w_ext t) ∧ (∑ t : Fin (N + 1), w_ext t = 1)) ∧
    ((∀ i t, 0 ≤ pA_ext i t) ∧ (∀ t, ∑ i : Fin kA, pA_ext i t = 1)) ∧
    ((∀ j t, 0 ≤ pB_ext j t) ∧ (∀ t, ∑ j : Fin kB, pB_ext j t = 1)) ∧
    (∀ i j, ∑ t : Fin (N + 1), w_ext t * pA_ext i t * pB_ext j t =
      α i * β j * (1 - v * dot_nm i j)) := by
  intro lam w_ext pA_ext pB_ext
  have hlam_nn : 0 ≤ lam := div_nonneg hv_nn (le_of_lt hv_hi_pos)
  have hlam_le : lam ≤ 1 := (div_le_one hv_hi_pos).mpr hv_le
  have hv_hi_ne : v_hi ≠ 0 := ne_of_gt hv_hi_pos
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro t; dsimp only [w_ext]
    split_ifs with h
    · exact mul_nonneg hlam_nn (hw_nn ⟨t.val, h⟩)
    · linarith
  · rw [Fin.sum_univ_castSucc]
    have h1 : ∀ s : Fin N, w_ext s.castSucc = lam * w s := fun s => by
      simp [w_ext, Fin.val_castSucc, s.isLt]
    have h2 : w_ext (Fin.last N) = 1 - lam := by
      simp [w_ext, Fin.val_last]
    simp_rw [h1, h2, ← Finset.mul_sum, hw_sum]; ring
  · intro i t; dsimp only [pA_ext]
    split_ifs with h
    · exact hpA_nn i ⟨t.val, h⟩
    · exact hα_nn i
  · intro t; dsimp only [pA_ext]
    split_ifs with h
    · exact hpA_sum ⟨t.val, h⟩
    · exact hα_sum
  · intro j t; dsimp only [pB_ext]
    split_ifs with h
    · exact hpB_nn j ⟨t.val, h⟩
    · exact hβ_nn j
  · intro t; dsimp only [pB_ext]
    split_ifs with h
    · exact hpB_sum ⟨t.val, h⟩
    · exact hβ_sum
  · intro i j
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ s : Fin N, w_ext s.castSucc * pA_ext i s.castSucc * pB_ext j s.castSucc =
        lam * (w s * pA i s * pB j s) := fun s => by
      simp [w_ext, pA_ext, pB_ext, Fin.val_castSucc, s.isLt]; ring
    have h2 : w_ext (Fin.last N) * pA_ext i (Fin.last N) * pB_ext j (Fin.last N) =
        (1 - lam) * (α i * β j) := by
      simp [w_ext, pA_ext, pB_ext, Fin.val_last]; ring
    simp_rw [h1, h2, ← Finset.mul_sum, hLhv i j]
    dsimp only [lam]
    field_simp; ring

end WernerPovmLhv
