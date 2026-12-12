module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LatticeQ
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Connected.PathConnected

/-!
# Local continuation of an AV marking

On a suitable neighborhood in the base we can extend any given marking
to a continuous family satisfying real-analytic continuation for the J
matrices. The neighborhood can be taken path-connected, arbitrarily small.
The joint continuity statement can also be used to trivialize all torus
fibres in that neighborhood.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Set Filter Topology

variable {B : Scheme.{0}} {S : SFT B} {b : B.pt ℂ}

/-- A local family of markings with the continuation property. -/
structure Moving (A : AGp S.X) (U : Set (S.pt b)) (n : Type) [Fintype n] where
  mark (x : U) : A.Mark x.val.val n
  continuous : Continuous (fun p : U × (n → ℝ) =>
    (A.exp _ ((mark p.1).real p.2)).val)
  continuous_J (i j : n) : Continuous (fun x => (mark x).J i j)
  propagate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (n → n → ℝ) → E)
    (hf : ∀ y, AnalyticAt ℝ f y)
    (x : U) (hx : ∀ᶠ y in 𝓝 x, f (fun i j => (mark y).J i j) = 0)
    (y : U) : f (fun i j => (mark y).J i j) = 0

/-- Assembly point for local continuation. -/
class FamilyTheory : Prop where
  extend {B : Scheme.{0}} {S : SFT B} [Smooth S.π] {b : B.pt ℂ}
      {n : Type} [Fintype n] {A : AGp S.X} (hA : A.AbVar)
      (s : S.pt b) (m : A.Mark s.val n)
      (V : Set (S.pt b)) (hV : V ∈ 𝓝 s) :
    ∃ (U : Set (S.pt b)) (p : s ∈ U) (d : Moving A U n), U ⊆ V ∧
      IsOpen U ∧ IsPathConnected U ∧ d.mark ⟨s,p⟩ = m ∧
      (m.Integral → ∀ x, (d.mark x).Integral)

end OAI.NumberTheory.Transcendence.AGp
