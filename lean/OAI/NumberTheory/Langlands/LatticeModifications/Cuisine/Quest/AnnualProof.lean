module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Cheers
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.SubtitleCaption
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Oration

/-!
# Annual movement via Capsule
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply Mandate Lander Author
open scoped Ac

variable [Serre.Available.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    {U : UFrame I} {K : Ac.{0}} [Tensor K] {E : Costumer K}
    {σ : Script} {T : Lander.Plate l E σ}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Lander.Tape T D} {b : Album x U} {P : Site l y}
    {a : Year b P} {H : Head P} {c : Census} {g : Sovereign}

private lemma roll_of [Teller.Deposit.EarnLaw] [Primetime.DeltaCI]
    (matinee : a.Matinee c) (enough : H.Enough c g.min)
    (cast : ∀ Ω, 0 < Worth.mass Ω Ω → ∃ T σ, (Plot.mk H T Ω σ).Approved c g)
    (cheer : ∀ j : Jubilee P, j.Valid c g →
      ∀ staff, Staff.Valid staff U →
        Cheers a.cab j.H j.L j.X j.Y staff.x staff.y j.Ω) :
    Roll a.cab H := by
  have marshal : Marshal a.cab H := by
    refine marshal_of_grant (matinee.grant H enough.toGood) matinee.good (fun d => ?_)
    exact ⟨_,_,matinee.age
      (by cases d; exact ⟨_,P.i.2⟩; exact ⟨_,P.j.2⟩)
      (by cases d; exact Finset.subset_union_left; exact Finset.subset_union_right),rfl⟩
  have marches := marches_of_cast a.cab H marshal cast _
    (fun j v => cheer j v _ (Staff.one matinee.valid))
  refine marches.roll matinee.good ?_
  have wc : a.cab.U.CI := matinee.ci
  intro r x y μ rev Ω
  exact Primetime.DeltaCI.assemble rev Ω

lemma roll_ground [Teller.Deposit.EarnLaw] [Primetime.DeltaCI]
    (air : ∀ (j : Jubilee P) (e : Staff _), j.Valid c g → e.Valid U → j.Wages a.cab c e →
      Sleeve.Capsule (j.bourse a.cab e) (j.duo a.cab e)
        (Lighthouse.lease (j.envelope a.cab e.z))
        (march a.cab j.H false j.X) (march a.cab j.H true j.Y))
    (active : a.Active c g) (enough : H.Enough c g.min)
    (cast : ∀ Ω, 0 < Worth.mass Ω Ω → ∃ T σ, (Plot.mk H T Ω σ).Approved c g) :
    Roll a.cab H := by
  refine roll_of active.toMatinee enough cast ?_
  intro j v e hd
  have w := active.prelude.wages j v e hd
  refine ⟨_,j.duo a.cab e,j.booth a.cab e, _,_,rfl,rfl,?_,w.radiance.valid,air j e v hd w⟩
  intro u l r
  exact booth_eq a.cab (j.sailX a.cab e) (j.sailY a.cab e) u l r

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
