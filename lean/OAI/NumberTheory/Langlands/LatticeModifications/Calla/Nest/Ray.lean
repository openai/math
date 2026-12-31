module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Flame
import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Glow

/-!
# Extending to larger widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply

open Finset

variable {I : Type} {U : UFrame I}
variable {A : Badges} {z : I → Badge → ℕ}
variable {f : Face}

lemma Nest.extend (n : Nest U A z) (h : Hot U A z)
    (sub : A.face ⊆ f) (y : Col → ℚ)
    (gt : ∀ c ∈ f, A.width c < y c)
    (zero : ∀ c ∉ f, y c = 0) :
    ∃ W : Badges, A ⊆ W ∧ W.face = f ∧ W.width = y ∧ Nest U W z ∧ Hot U W z ∧
      ∃ a ∈ A, Fast U W z a := by
  obtain ⟨a,g⟩ := n.glow h
  obtain ⟨W,s,eq,width,G⟩ := g.land sub y gt
  refine ⟨W,s,eq,?_,G.nest,G.hot,a,g.fast.1,G.fast⟩
  funext c
  by_cases hc : c ∈ f
  · exact width c hc
  rw [zero _ hc]
  refine Finset.sum_eq_zero ?_
  intro b hb
  exact ite_eq_right fun e => hc (eq ▸ mem_image.mpr ⟨_,hb,e⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
