module

public import OAI.NumberTheory.Langlands.Preserves
public import OAI.NumberTheory.Langlands.LMS.LMSHeightBeam
public import OAI.NumberTheory.Langlands.EN.LiftGeo

/-!
# Beam: propagation of joint Jensen tests
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

open EN Rack

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : LMS C} {T : LMS D} {K : LabelKit} {G : Geo K}
  {F : SGFun K.groupoid (Row.core C)} {F' : SGFun K.groupoid (Row.core D)}
  {area : ℝ} {d : ∀ A, ℝ → S A}

/-- Raw tests give tests on the lifts of beams.

A raw family `x` qualifies if it and all of its warmings are in the raw
collection; no closure under warming is needed for that collection
as a whole. -/
def Beam.Jensen (B : Beam F area S d G) (L : LiftGeo G T F') : Prop :=
  ∀ ⦃Ω : Type⦄ [TopologicalSpace Ω] ⦃J : JensenTest Ω⦄, J.Regular →
    ∀ ⦃g : Gens S Ω⦄, Sound J S g →
      ∃ g', Sound J T g' ∧
        ∀ a ⦃x : Ω → S (F.row a)⦄, x ∈ g _ →
          (∀ t : ℝ, 0 ≤ t → (fun s ↦ flow (d _) (x s) t) ∈ g _) →
          (fun s ↦ L.map (B.wk a (x s))) ∈ g' _

end OAI.NumberTheory.Langlands.LMS
