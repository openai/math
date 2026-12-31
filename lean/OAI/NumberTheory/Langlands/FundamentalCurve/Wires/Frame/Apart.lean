module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Split
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Col-disjoint physical hypothesis

For actors x,y, asymptotic sharpness of the triangle inequality, hereditarily
under any kernel splits. This is the interface to the physical overlap lemma.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Filter Topology Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P}
variable (F : W.Frame d) (s : Scores A d.R)

/-- Asymptotic sharpness at x/y. -/
def Sharp (x y : d.Rˣ) : Prop :=
  Tendsto (fun n : ℕ =>
    (s.height ((x : d.R) ^ (2 ^ n)) +
      s.height ((y : d.R) ^ (2 ^ n)) -
      s.height (((x / y : d.Rˣ) : d.R) ^ (2 ^ n))) / 2 ^ n)
    atTop (𝓝 0)

/-- An overlap invariant through splitting. -/
structure ApartRelation (r : d.Rˣ → d.Rˣ → Prop) : Prop where
  sharp {x y} : r x y → Sharp s x y
  split {B : Type} [CommRing B] [Algebra k B]
      {ρ σ τ : B →ₐ[k] d.R} {b : B} {u v : Bˣ} :
    (∀ x, s.rat (ρ x)) → F.Splits ρ b σ τ →
    r (Units.map ρ u) (Units.map ρ v) →
    r (Units.map σ u) (Units.map σ v) ∧ r (Units.map τ u) (Units.map τ v)

/-- Hereditary triangle sharpness. -/
def Apart (x y : d.Rˣ) : Prop :=
  ∃ r, F.ApartRelation s r ∧ r x y

lemma apartRelation : F.ApartRelation s (F.Apart s) where
  sharp := by
    rintro x y ⟨_, h, hxy⟩
    exact h.sharp hxy
  split := by
    rintro _ _ _ _ _ _ _ _ _ hρ hf ⟨_, h, hxy⟩
    obtain ⟨h1,h2⟩ := h.split hρ hf hxy
    exact ⟨⟨_, h, h1⟩, ⟨_, h, h2⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
