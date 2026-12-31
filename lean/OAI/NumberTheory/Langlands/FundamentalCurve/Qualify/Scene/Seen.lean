module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight.Gap

/-!
# Joint generic and local readings by a scene
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v) (Z : Gate L) {A : R.N}

def δ (_s : Scene t C v) (Z : Gate L) (e d : Expr D A) : ℝ :=
  t.mult * v.d Z.1.profile e d

def draw (a : SeedExpr D A) (i : s.ι) : (out t C Z A).Cut :=
  (s.j i).eval Z a

/-- Simultaneously approximated in local windows and generically. -/
def Seen (e : Expr D A) (x : s.ι → (out t C Z A).Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : SeedExpr D A,
    s.δ Z e (ext a) < ε ∧ ∀ᶠ i in s.F, dist (x i) (s.draw Z a i) < ε

include s in
theorem mult : 0 < t.mult := s.valid.mult_pos

variable (e d a b : Expr D A)

theorem δ_self : s.δ Z e e = 0 := by rw [δ, v.d_self, mul_zero]
theorem δ_comm : s.δ Z e d = s.δ Z d e := by unfold δ; rw [v.d_comm]
theorem δ_nonneg : 0 ≤ s.δ Z e d := mul_nonneg s.mult.le (v.d_nonneg ..)

theorem δ_triangle : s.δ Z e a ≤ s.δ Z e d + s.δ Z d a := by
  unfold δ
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (v.d_triangle ..) s.mult.le

theorem δ_change : |s.δ Z e d - s.δ Z a b| ≤ s.δ Z e a + s.δ Z d b := by
  apply abs_sub_le_iff.mpr
  constructor
  · linarith [s.δ_triangle Z e a d, s.δ_triangle Z a b d, s.δ_comm Z d b]
  · linarith [s.δ_triangle Z a e b, s.δ_triangle Z e d b, s.δ_comm Z e a]

theorem δ_sup : s.δ Z (e ⊔ d) (a ⊔ b) ≤ s.δ Z e a + s.δ Z d b := by
  unfold δ
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (v.d_sup ..) s.mult.le

theorem δ_inf : s.δ Z (e ⊓ d) (a ⊓ b) ≤ s.δ Z e a + s.δ Z d b := by
  unfold δ
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (v.d_inf ..) s.mult.le

theorem seed (a : SeedExpr D A) : s.Seen Z (ext a) (s.draw Z a) :=
  fun _ h => ⟨a, (s.δ_self ..).trans_lt h,
    Eventually.of_forall fun _ => (dist_self _).trans_lt h⟩

theorem seed_gap (a b : SeedExpr D A) : ∀ᶠ i in s.F, gap (s.draw Z a i) (s.draw Z b i) =
    t.mult * v.g Z.1.profile (ext a) (ext b) := by
  filter_upwards [s.read Z b, s.read Z (a ⊔ b)] with i h h'
  rw [v.g_eq, mul_sub]
  change _ = _ - t.mult * v.col Z.1.profile (ext (a ⊔ b))
  rw [← h, ← h']
  change gap _ _ = gap ⊤ (s.draw Z b i) - gap ⊤ (s.draw Z a i ⊔ s.draw Z b i)
  simp only [gap_eq, top_sup_eq]
  ring

theorem seed_dist (a b : SeedExpr D A) : ∀ᶠ i in s.F, dist (s.draw Z a i) (s.draw Z b i) =
    s.δ Z (ext a) (ext b) := by
  filter_upwards [s.seed_gap Z a b, s.seed_gap Z b a] with i h h'
  rw [δ, Sight.d, mul_add, ← h, ← h']
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
