module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.View.Sunup

/-!
# Hydra through invitations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]

variable [VelocityKit.{0}] {a : Watch W T} {D : Type} {wanted : Visitor W T → Prop}

theorem Range.outlook (h : Range a wanted) (hp : ∀ d, wanted (Visitor.plain d)) :
    a.Outlook := by
  intro D z
  have e := h (fun i => Visitor.plain (z i)) (fun _ => hp _)
  have j : a.pier ∘ z = (fun i => (Visitor.plain (z i)).pier a) :=
    funext fun _ => (Visitor.pier_plain _ _).symm
  rw [j]
  exact e

theorem Range.hydra [Vesper] (h : Range a wanted)
    (guide : Cafe.Guide S W.bg W.good)
    (z : D → Visitor W T) (hz : ∀ i, wanted (z i))
    {s : Style S} {f : Face} {x : Col → S.clock.Color}
    (ready : ∀ i, s.Ready (z i).l)
    (short : ∀ i, s.Short (z i).d.donor.p f x) :
    Legation.Hydra (fun i => (z i).row a s x) f := by
  obtain ⟨_,ok⟩ := h z hz
  exact (ok.morning id ready short).hydra guide fun i => W.good_o _ _ (z i).d.strong _


end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
