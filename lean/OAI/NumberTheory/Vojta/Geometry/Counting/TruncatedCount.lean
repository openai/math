module

public import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator
public import OAI.NumberTheory.Vojta.Geometry.Height.WeilHeight

/-! Interface for truncated counting functions. -/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Filter NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

/-- Existence of an integral proper model over the ring of integers. -/
def ProperModelExists : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π] [IsIntegral X],
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (p : Y ⟶ Sp (𝓞 K)),
      IsProper p ∧ ∃ j, IsPullback j π p (Sp.map (algebraMap (𝓞 K) K))

structure CountSpec : Prop where
  model {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
      (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] (S : Finset (FinPlace K)) :
      ∃ M : ReductionModel π, M.S = S
  finite_contact {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
      (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
      {F : Type} [Field F] [NumberField F] (x : X.pt F) (hx : x.support ∉ D) :
      {w | M.contact D x w}.Finite
  finite_local {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
      (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
      {F : Type} [Field F] [NumberField F] (x : X.pt F) (hx : x.support ∉ D) :
      Function.HasFiniteSupport (M.localCount D x)
  center {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
      (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
      {I : Type} {u : Ultrafilter I}
      {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
      {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)} {c : X} (hc : IsCenter u x v c)
      (mv : Tendsto (fun i => (v i).base) u cofinite) :
      ∀ᶠ i in u, ∀ w : FinPlace (F i), v i = .fin w → (M.contact D (x i) w ↔ c ∈ D)
  pull {K : Type} [Field K] [NumberField K] {X Y : Scheme.{0}} {π : X ⟶ Sp K}
      {q : Y ⟶ Sp K} (M : ReductionModel π) (N : ReductionModel q)
      (f : Y ⟶ X) {D : Set X} (hD : IsClosed D) :
      ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (y : Y.pt F),
        f y.support ∉ D → |N.count (f ⁻¹' D) y - M.count D (f.pt y)| ≤ C

lemma CountSpec.exists_model (h : CountSpec) {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] : Nonempty (ReductionModel π) :=
  ⟨(h.model π ∅).choose⟩

end OAI.NumberTheory.Vojta.Geometry
