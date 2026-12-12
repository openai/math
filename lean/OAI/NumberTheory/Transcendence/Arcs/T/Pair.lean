module

public import OAI.NumberTheory.Transcendence.Arcs.T.Statement
public import OAI.NumberTheory.Transcendence.Fields.Core
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The qualitative two-tori converse: template for coefficient fields

We formulate it only assuming qualitative convergence on pairs of
**tori**, namely SL-images of the square torus with one mark.
As in `thm:arcs`, convergence is joint with the arc parameter,
and the marginal limit measures have support the entire respective
orbit closures. We need only the rotation arcs on [0,1].

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.T

open Set SL2 MeasureTheory Surface
open scoped unitInterval ComplexConjugate

namespace Square

abbrev X := UnitAddCircle × UnitAddCircle

abbrev profile : Profile where
  X := X
  lpc := by
    have h : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    exact (h.prodMap h).isQuotientMap.locallyPathConnectedSpace
  marks := {0}
  finite := finite_singleton _
  nonempty := singleton_nonempty _
  k _ := 1
  k_pos _ := Nat.one_pos
  k_one _ := rfl

def proj : ℂ →+ X where
  toFun z := (z.re, z.im)
  map_add' _ _ := by simp
  map_zero' := by simp

/-- Every path integral equals net displacement of the lift. -/
def IsSquare (α : Raw profile) : Prop :=
  ∀ ⦃x y : profile.X⦄ (p : Path x y) (f : C(I, ℂ)), (∀ t, proj (f t) = p t) →
    α.c.ev (.mk p) = f 1 - f 0

end Square

/-- Qualitative convergence on pairs (particular twist family b),
on one-marked tori as explicit in `Square`, forgetting any level. -/
def Presentations.Pair (P : Presentations) (E : IntermediateField qbar ℂ)
    (b : ℝ → G) : Prop :=
  ∀ (α : Raw Square.profile), Square.IsSquare α →
  let B : Profiles := ⟨Square.profile, ⟨α⟩⟩
  let C := P.C B
  ∀ x : Bool → C.Y,
    (∀ i, ∃ g : G, (x i).val = g • (P.realize B).q α) →
    (∀ i, C.Over E (x i)) →
  ∀ t : Bool → ℝ, Function.Injective t → (∀ i, IsAlgebraic ℚ (t i)) →
    ∃ m : Bool → Measure (C.Space ⊤),
      (∀ i, IsProbabilityMeasure (m i)) ∧
      (∀ i, (m i).support = closure (MulAction.orbit G (C.forget ⊤ (x i)))) ∧
      Convergence (fun i => b (t i) • C.forget ⊤ (x i)) rot (Measure.pi m) (Icc 0 1)

structure ConverseTemplate : Prop where
  pairs_rot (P : Presentations) (r) (E) (h : P.Theorem r E) : P.Pair E rot
  pairs_geo (P : Presentations) (E) (h : P.Theorem True E) : P.Pair E geoExp
  fields
    (P : Presentations) (F Flat : IntermediateField qbar ℂ)
    (le : Flat.acl ≤ F.acl) (stable : ∀ z ∈ F.acl, conj z ∈ F.acl)
    (full : P.Pair F.acl rot)
    (flat : P.Pair Flat.acl geoExp)
    (β : qbar) (ne : β ≠ 0) :
    Transcendental Flat (Complex.exp β) ∧
    ((β : ℂ).im ≠ 0 → Transcendental F (Complex.exp β))

end OAI.NumberTheory.Transcendence.Arcs.T
