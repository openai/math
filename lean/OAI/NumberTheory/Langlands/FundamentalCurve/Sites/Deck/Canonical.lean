module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Deck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Universal

/-!
# Canonical covering torsor of a discrete quotient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

namespace Deck

variable {G : Type} [Group G] (S : Deck D G)

/-- The transport of the covering right torsor. Restriction sends coordinates by left
multiplication by the inverse tag: the canonical lift of a test is the test itself,
and changing the lift by g uses the move by g⁻¹. In universality the group here
has discrete topology. -/
def canonical [TopologicalSpace G] : TransLaw S.quot G where
  trans f := .const _ (S.tag f)⁻¹
  trans_id _ _ := by simp
  trans_comp _ _ _ := by simp

@[simp] theorem canonical_trans [TopologicalSpace G] {X Y : S.quot.Test} (f : X ⟶ Y) (x) :
    S.canonical.trans f x = (S.tag f)⁻¹ := rfl

/-- Universal covering torsor, for discrete groups (even metrizable groups).
No ambient topology on G is used. -/
def UniversalDiscrete : Prop :=
  letI : TopologicalSpace G := ⊥
  Universal S.canonical

end Deck

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
