module

public import OAI.NumberTheory.Langlands.LMS.CloseShadow
public import OAI.NumberTheory.Langlands.LMSPull
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Joint laws through an LMS embedding changing rows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter
universe u

variable {C D : Ac.{u}} [Tensor C] [Rows C] [Tensor D] [Rows D] {S : LMS C} {T : LMS D}
  {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {ν : Measure Ξ} [IsProbabilityMeasure ν] {K : Ξ → LMS D}

def Disintegration.bend (d : Disintegration T ν K) (F : RowFun C D) :
    Disintegration (T.pull F) ν (fun j => (K j).pull F) where
  rep x := d.rep x
  integrable_dist_sq := d.integrable_dist_sq
  integral_dist_sq := d.integral_dist_sq
  rep_zero A := d.rep_zero _
  rep_shift x t := d.rep_shift x t
  rep_act e x := d.rep_act (F.rowIso e) x
  rep_sum h x y := by
    filter_upwards [d.rep_act (F.sumIso h) (T.sum (F.same h) x y),
      d.rep_sum (F.same h) x y] with j a b
    exact a.trans (congrArg _ b)
  rep_mul {A B} x y := by
    filter_upwards [d.rep_act (F.mulIso A B) (T.mul x y), d.rep_mul x y] with j a b
    exact a.trans (congrArg _ b)
  rep_sup := d.rep_sup
  rep_inf := d.rep_inf

def Embedding.toGraphRel {V : LMS C} (f : S.Embedding V) : S.Rel V where
  has x y := f x = y
  zero A := f.map_zero A
  act := by rintro _ _ _ _ rfl; exact fun _ => f.map_act ..
  shift := by rintro _ _ _ rfl; exact fun _ => f.map_shift ..
  sum := by rintro _ _ _ _ _ _ rfl rfl; exact fun _ => f.map_sum ..
  mul := by rintro _ _ _ _ _ _ rfl rfl; exact f.map_mul ..

variable [∀ i, (L i).Pure] [∀ j, (K j).Pure]

theorem Embedding.jointLaw {F : RowFun C D} (f : S.Embedding (T.pull F))
    (d : Disintegration S μ L) (e : Disintegration T ν K) :
    Nonempty (JointLaw d (e.bend F) f.toGraphRel) := by
  apply exists_jointLaw
  rintro _ _ _ _ _ rfl rfl
  exact (f.dist_map ..).symm

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem TwinLaw.Match.ae_le_iff {m : TwinLaw μ ν} {f : Ω → ℝ} {g : Ξ → ℝ}
    (h : m.Match f g) (t) :
    (∀ᵐ i ∂μ, f i ≤ t) ↔ ∀ᵐ j ∂ν, g j ≤ t := by
  rw [ae_iff, ae_iff]
  exact (m.mass ((measurableSet_le h measurable_const).compl)).2.2 ▸ Iff.rfl

theorem Embedding.ae_bound_iff {F : RowFun C D} (f : S.Embedding (T.pull F))
    (d : Disintegration S μ L) (e : Disintegration T ν K)
    {A B} (g : Row.Iso (F.row A) B) (x : S A) (t) :
    (∀ᵐ i ∂μ, dist (d.rep x i) 0 ≤ t) ↔
     ∀ᵐ j ∂ν, dist (e.rep (T.act g (f x)) j) 0 ≤ t := by
  obtain ⟨h⟩ := f.jointLaw d e
  refine Iff.trans (eventually_congr ?_) (((h.match_dist (x := x) rfl (f.map_zero A)).ae_le_iff t).trans
    (eventually_congr ?_))
  · filter_upwards [d.rep_zero A] with i a; rw [a]
  · filter_upwards [e.rep_zero (F.row A), e.rep_act g (f x)] with j a b
    change dist (e.rep (f x) j) (e.rep 0 j) ≤ t ↔ _
    rw [a, b]
    rw [← (K j).act_zero g, dist_act]

end OAI.NumberTheory.Langlands.LMS

