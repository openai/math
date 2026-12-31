module

public import OAI.NumberTheory.Langlands.Search.Lift
public import OAI.NumberTheory.Langlands.Search.GaussBasic
public import OAI.NumberTheory.Langlands.Grid.Cogrid
import OAI.NumberTheory.Langlands.Search.LiftPair
import OAI.NumberTheory.Langlands.Grid.CogridCriterion
import OAI.NumberTheory.Langlands.GaussianBasic

/-!
# Gaussian lifts: grids

A lift maps, in effect, the realized cone of any source grid to a flat. For a
tuple lift use the product of cones. Finite families then have a common grid by
the pairing criterion. And in any joint realization we have Gaussianity as a
family: we may work in the space of differences of realizable lift outputs,
where pair Gaussianity applies.
-/

public section

namespace OAI.NumberTheory.Langlands.Search
open _root_.MeasureTheory ProbabilityTheory

variable {L S : Type} [CompleteLattice L] [Ranked L] [CompleteLattice S] [Ranked S]
  {ι : Type} [Fintype ι] {Λ : ℝ}

variable [CutOK L] [CutOK S]

namespace IsTupleLift

variable {H : (ι → Score L) → Score S} (h : IsTupleLift Λ H)
include h

lemma cogrid {κ : Type} [Finite κ] {F : κ → ι → Score L} (hF : ∀ j i, (F j i).L2)
    (g : ∀ i, Grid.Cogrid (fun j => F j i)) :
    Grid.Cogrid (fun j => H (F j)) := by
  let A := {U : ι → Score L // (∀ i, (U i).L2) ∧
    ∀ i, ∃ x, (g i).grid.Realizes (U i) x}
  let : Add A := ⟨fun X Y =>
    ⟨X.1 + Y.1, fun i => (X.2.1 i).add' (Y.2.1 i), fun i => by
      obtain ⟨_,hx⟩ := X.2.2 i
      obtain ⟨_,hy⟩ := Y.2.2 i
      exact ⟨_, hx.add hy⟩⟩⟩
  let v (j) : A := ⟨F j, hF j, fun i => ⟨_, (g i).realizes j⟩⟩
  let f : A → Score2 S := fun X => ⟨_, h.l2 X.2.1⟩
  refine Grid.Cogrid.of_flat f (fun X Y => ?_) (fun X Y Z => ?_) v
  · exact Score2.toScore_injective (h.add X.2.1 Y.2.1)
  · have p (U : A) : pairing (f U) (f Z) = tuplePair U.1 Z.1 / (den L * Λ ^ 2) :=
      (Score2.pairing_eq ..).trans (h.pair U.2.1 Z.2.1)
    have q (i) : ((X+Y).1 i).pair (Z.1 i) =
        (X.1 i).pair (Z.1 i) + (Y.1 i).pair (Z.1 i) := by
      obtain ⟨_,x⟩ := X.2.2 i
      obtain ⟨_,y⟩ := Y.2.2 i
      obtain ⟨_,z⟩ := Z.2.2 i
      exact x.add_pair y z (X.2.1 i) (Y.2.1 i) (Z.2.1 i)
    simp only [p, tuplePair, q, Finset.sum_add_distrib, add_div]

lemma space {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] (G : Grid Ω S) :
    ∃ E : GSpace G.law, ∀ {F : ι → Score L} {x}, (∀ i, (F i).L2) →
      G.Realizes (H F) x → x ∈ E.space := by
  let P (x) := ∃ F, (∀ i, (F i).L2) ∧ G.Realizes (H F) x
  have z : P 0 := ⟨0, fun _ => Score.bounded_zero.l2, by rw [h.zero]; exact G.realizes_zero⟩
  have add : ∀ {x y}, P x → P y → P (x+y) := by
    rintro _ _ ⟨X,hX,x⟩ ⟨Y,hY,y⟩
    exact ⟨X+Y, fun i => (hX i).add' (hY i), by rw [h.add hX hY]; exact x.add y⟩
  have sc : ∀ {x t}, 0 ≤ t → P x → P ((t:ℝ) • x) := by
    rintro _ t ht ⟨X,hX,x⟩
    exact ⟨fun i => (X i).scale t, fun i => (hX i).scale' t,
      by rw [h.scale hX]; exact x.scale ht⟩
  let M : Submodule ℝ (Ω → ℝ) := {
    carrier := {f | ∃ x y, P x ∧ P y ∧ f = x-y}
    zero_mem' := ⟨_, _, z, z, by simp⟩
    add_mem' := by
      rintro _ _ ⟨_,_,x,y,rfl⟩ ⟨_,_,u,v,rfl⟩
      exact ⟨_, _, add x u, add y v, by abel⟩
    smul_mem' := by
      rintro t _ ⟨_,_,x,y,rfl⟩
      rcases le_total 0 t with ht | ht
      · exact ⟨_, _, sc ht x, sc ht y, smul_sub ..⟩
      · exact ⟨_, _, sc (neg_nonneg.mpr ht) y, sc (neg_nonneg.mpr ht) x,
          by simp only [smul_sub, neg_smul]; abel⟩ }
  refine ⟨⟨M, ?_, ?_⟩, fun {F x} u v => ⟨x, 0, ⟨_, u, v⟩, z, by simp⟩⟩
  · rintro _ ⟨_,_,⟨_,_,x⟩,⟨_,_,y⟩,rfl⟩
    exact x.meas.sub y.meas
  · rintro _ ⟨x,y,⟨X,hX,hx⟩,⟨Y,hY,hy⟩,rfl⟩
    have hg : IsGaussian (G.law.map (x-y)) := by
      have t := Gaussian.map_pair (h.isGaussian_pairLaw hX hY) 1 (-1)
      rw [hx.pairLaw hy, Measure.map_map (by fun_prop) (hx.meas.prodMk hy.meas)] at t
      change IsGaussian (G.law.map (fun ω => x ω - y ω))
      simpa [Function.comp_def, sub_eq_add_neg] using t
    have hm : ∫ ω, (x-y) ω ∂G.law = 0 := by
      simp only [Pi.sub_apply]
      rw [integral_sub (hx.integrable (h.l2 hX).l1) (hy.integrable (h.l2 hY).l1),
        ← hx.mean, ← hy.mean, h.mean hX, h.mean hY, sub_zero]
    refine (Gaussian.map_eq ⟨(hx.meas.sub hy.meas).aemeasurable, hg⟩).trans ?_
    rw [hm, variance_of_integral_eq_zero (hx.meas.sub hy.meas).aemeasurable hm]
    simp only [sq]

lemma joint {Ω κ : Type} [Preorder Ω] [MeasurableSpace Ω] {F : κ → ι → Score L}
    (hF : ∀ j i, (F j i).L2) {G : Grid Ω S} {x : κ → Ω → ℝ}
    (hx : ∀ j, G.Realizes (H (F j)) (x j)) : Joint G.law x := by
  obtain ⟨E,e⟩ := h.space G
  exact ⟨_, fun j => e (hF j) (hx j)⟩

end IsTupleLift
end OAI.NumberTheory.Langlands.Search
