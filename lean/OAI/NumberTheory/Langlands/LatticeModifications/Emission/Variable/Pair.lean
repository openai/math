module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable.Grows
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

/-!
# Widen all years at one ratio
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable

open Supply

variable {K : Ac.{0}} [Tensor K] {S : Script} {X : Type}
variable {I J : Type}
variable (v : Variable K S X)

def pair (d e : I → X) : PairYears K (S.theme I) :=
  ⟨v.years d, fun i => v.lamp (e i)⟩

structure Stretches (d e : I → X) (r : ℝ) : Prop where
  pos : 0 < r
  slides (i : I) : ∃ s : v.Slide (d i) (e i), s.Valid r

variable {v} {d e : I → X} {r : ℝ}

lemma Grows.stretches {a : X → ℝ} (g : v.Grows a) (pos : 0 < r)
    (h : ∀ i, 0 < a (d i)) (le : ∀ i, a (d i) ≤ a (e i))
    (eq : ∀ i, a (d i) / a (e i) = r) : v.Stretches d e r :=
  ⟨pos, fun i => eq i ▸ g _ _ (h i) (le i)⟩

lemma Stretches.comp (h : v.Stretches d e r) (f : J → I) :
    v.Stretches (d ∘ f) (e ∘ f) r :=
  ⟨h.pos, fun j => h.slides (f j)⟩

lemma Stretches.spans (h : v.Stretches d e r) (U : UFrame I) :
    (v.pair d e).Spans U r := by
  choose s hs using h.slides
  exact ⟨s, h.pos, fun _ => r, tendsto_const_nhds, .of_forall hs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable
