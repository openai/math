module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
public import OAI.NumberTheory.Langlands.Profile.Translate
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Leakage at an arbitrary center
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open scoped NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

def hinge (v : TimeGroup G) (p : Profile G) : Profile G :=
  let c : ℝ≥0 := ⟨scale v,(scale_pos v).le⟩
  c • p.left v⁻¹

section
omit [CompactSpace G]
variable (v : TimeGroup G) (p : Profile G)

theorem hinge_apply (z) : (hinge v p) z = scale v * p (v*z) := by
  unfold hinge
  erw [Profile.smul_apply,Profile.left_apply,inv_inv]; rfl

theorem hinge_mono : Monotone (hinge v) := by
  intro p q h z
  rw [hinge_apply,hinge_apply]
  exact mul_le_mul_of_nonneg_left (h _) (scale_pos v).le

@[simp] theorem hinge_one : hinge 1 p = p := by ext; simp [hinge_apply]

theorem hinge_continuous (h : Continuous p) : Continuous (hinge v p) := by
  simp_rw [show (hinge v p).toFun = _ from funext (hinge_apply v p)]
  fun_prop

end

theorem mass_hinge (v : TimeGroup G) (p : Profile G) :
    (hinge v p).mass = scale v * p.mass := by
  unfold hinge
  erw [Profile.mass_smul,Profile.mass_left]; rfl

namespace Tower.Active.Diagonal


variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {e : T.Active y} (d : e.Diagonal)

/-- All-axis leakage at v. The tester is recentered from 1 to v;
diagonal depth is adjusted by `hinge`. -/
def Hinged (v : T.Z) : Prop :=
  ∀ i hi (A : T.Atlas) [A.Valid] (p : Profile T.K)
    (_ : ∀ᵐ z ∂kappa T.K, LowerSemicontinuousAt p.toFun z)
    (c : ℝ) (_ : 0 < c) (ε : ℝ) (_ : 0 < ε),
    ∃ b ≤ p, p.mass - b.mass ≤ ε ∧
      ∀ᶠ f in Profile.thin T.K, ∀ (w : ℝ) (_ : c ≤ w) (hw : 0 ≤ w),
        d.Through i hi A p (hinge v b) (f.right v) hw

theorem hinged_one [d.Good] : d.Hinged 1 := by
  intro i hi A _ p hp c hc ε he
  simpa using d.leaks i hi A p hp c hc ε he

end Tower.Active.Diagonal
end OAI.NumberTheory.Langlands.FundamentalCurve
