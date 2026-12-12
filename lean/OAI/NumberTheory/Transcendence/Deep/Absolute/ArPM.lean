module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArLog
public import OAI.NumberTheory.Transcendence.Deep.Integral.Val

/-! Bases for integral period evaluation on arithmetic spaces. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.arSpace

variable {B k : Type} [CommRing B] [Field k]

instance valOK (p : ℕ) [Fact p.Prime] [CharZero k] (ι : B →+* k) (X : SchFT k) :
    PM.ValOK p ((arSpace ι).obj X) :=
  .of_field p X.π

/-- The tautological base, suitable for integral period evaluation
when B is a valuation subring. -/
abbrev taut (ι : B →+* k) : ValBase (arSpace ι) B :=
  𝟙 ((Functor.const _).obj (Sp B))

lemma taut_π (ι : B →+* k) (X : SchFT k) : (taut ι).π X = 𝟙 _ := rfl

lemma taut_pre {W : Type} [CommRing W] (ι : B →+* k) (σ : W →+* B) :
    (taut ι).pre σ = valBase ι σ :=
  ValBase.ext fun _ => Category.id_comp _

abbrev toVal (A : ValuationSubring k) (X : SchFT k) :
    (arSpace A.subtype).obj X ⟶ Deep.valBase A :=
  toBase _ X

lemma toVal_left (A : ValuationSubring k) (X : SchFT k) : (toVal A X).left = X.π := rfl
lemma toVal_right (A : ValuationSubring k) (X : SchFT k) :
    (toVal A X).right = (taut A.subtype).π X := rfl

lemma sft_toVal (A : ValuationSubring k) (X : SchFT k) :
    IsSFT (toVal A X).left :=
  inferInstanceAs (IsSFT X.π)

lemma proper_toVal (A : ValuationSubring k) (X : SchFT k) :
    IsProper (toVal A X).right :=
  inferInstanceAs (IsProper (𝟙 (Sp A)))

end OAI.NumberTheory.Transcendence.Deep.arSpace
