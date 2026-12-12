module

public import OAI.NumberTheory.Transcendence.Et.RelativeFiber
public import OAI.NumberTheory.Transcendence.PeriodSystems.PairTransport
import OAI.NumberTheory.Transcendence.Geo.PD.PairPull

/-!
# Families of closed pairs and their base changes

A closed pair over a base scheme gives an étale pair of the total spaces.
Cartesian maps of closed pairs induce compatible maps on these étale pairs.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open AlgebraicGeometry CategoryTheory Cell

variable {S T U : Scheme.{0}} {u : S ⟶ T} {v : T ⟶ U} {w : S ⟶ U}

/-- Family of pairs. -/
structure PairFamily (S : Scheme.{0}) where
  X : SFT S
  Y : SFT S
  f : Y ⟶ X
  closed : IsClosedImmersion f.hom

attribute [instance] PairFamily.closed

abbrev PairFamily.cell (P : PairFamily S) := Cell.pair P.f

abbrev PairFamily.pair (P : PairFamily S) := Et.SchPair.ofClosed P.f.hom

/-- A map of pair families exhibiting base change. -/
structure PairBaseChange (P : PairFamily S) (Q : PairFamily T) (u : S ⟶ T)
    extends PairMorphism u P.f Q.f where
  pb : toPairMorphism.Cartesian

variable {P : PairFamily S} {Q : PairFamily T} {R : PairFamily U}

namespace PairBaseChange

theorem isCartesian (d : PairBaseChange P Q u) : d.along.IsCart :=
  ((baseChangeCalculus (U := T)).onPair d.toPairMorphism).2.2.2.2 d.pb

abbrev pairHom (d : PairBaseChange P Q u) : P.pair.Hom Q.pair :=
  Et.SchPair.ofSquare _ _ _ _ d.toPairMorphism.square.symm

theorem exists_baseChange (Q : PairFamily T) (u : S ⟶ T) :
    ∃ P, Nonempty (PairBaseChange P Q u) := by
  obtain ⟨a, _, _, p⟩ := (baseChangeCalculus (U := T)).pairBase Q.f u
  exact ⟨⟨_, _, Q.f.baseChange u,
    MorphismProperty.of_isPullback (SFT.comm_baseChange _ _).pb inferInstance⟩, ⟨⟨a, p⟩⟩⟩

theorem exists_comp (t : u ≫ v = w) (d : PairBaseChange P Q u) (e : PairBaseChange Q R v) :
    ∃ c : PairBaseChange P R w, d.right ≫ e.right = c.right ∧
      d.along.base ≫ e.along.base = c.along.base := by
  obtain ⟨a, l, r, h⟩ := baseChangeCalculus.pairComp t d.toPairMorphism e.toPairMorphism
  refine ⟨⟨a, ?_⟩, r, (d.along.comp'_base e.along w t).symm.trans (congrArg Along.base h)⟩
  subst w
  exact ⟨l ▸ d.pb.1.paste_horiz e.pb.1, r ▸ d.pb.2.paste_horiz e.pb.2⟩

theorem exists_factor (t : u ≫ v = w) (e : PairBaseChange Q R v) (c : PairBaseChange P R w) :
    ∃ d : PairBaseChange P Q u, d.right ≫ e.right = c.right ∧
      d.along.base ≫ e.along.base = c.along.base := by
  obtain ⟨a, l, r, h⟩ := baseChangeCalculus.trianglePair t e.toPairMorphism c.toPairMorphism e.pb
  refine ⟨⟨a, ?_⟩, r, (a.along.comp'_base e.along w t).symm.trans (congrArg Along.base h)⟩
  exact ⟨.of_right (by rw [l, t]; exact c.pb.1) a.overLeft e.pb.1,
    .of_right (by rw [r, t]; exact c.pb.2) a.overRight e.pb.2⟩

theorem range_eq_preimage (d : PairBaseChange P Q u) :
    Set.range P.f.hom = d.right ⁻¹' Set.range Q.f.hom := by
  have h : SFT.Cart.Comm ⟨d.left, d.pb.1⟩ ⟨d.right, d.pb.2⟩ P.f Q.f :=
    d.square
  exact SFT.range_cart_sq h.pb.flip

/-- Canonical pull on the bang complexes is isomorphic
after pulling coefficients. -/
theorem pairHom_isPull (d : PairBaseChange P Q u) (K : Type) [Ring K] : (d.pairHom.arrow K).IsPull := by
  intro x i
  constructor
  · intro a b e
    have t := congrArg Subtype.val e
    exact Subtype.ext t
  · intro v
    exact ⟨⟨v.1, fun hx ↦ v.2 (not_not.mpr (d.range_eq_preimage.ge (not_not.mp hx)))⟩, rfl⟩

end PairBaseChange
end OAI.NumberTheory.Transcendence.PeriodSystems
