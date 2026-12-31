module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Ventilation
import OAI.NumberTheory.Langlands.VentReceipt
import OAI.Analysis.Langlands.Age.Extend
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# Proof of ventilation
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open Analysis.Langlands

open BlochKato Assay Lab EN _root_.MeasureTheory Filter TimeGroup
open scoped Topology RealInnerProductSpace

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {E : Engine B} {A : Lab finiteKit}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma Lamp.no_grad (L : Lamp E A V) (x : V) (f : Age G)
    (hf : ∀ z, f z = ⟪x,L.glow z⟫) (hH : Age.H f = 0) (hV : Age.V f = 0)
    (k) : L.log.ordinary k x = 0 := by
  have he z : ⟪L.glow z,x⟫ = f z := by rw [hf, real_inner_comm]
  simp only [Logbook.ordinary, log, he, inner_zero_left, integral_zero, finsum_zero,
    Lottery.avg_const, add_zero]
  cases k
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact hH
  · exact hV

private lemma Lamp.collect (L : Lamp E A V) (x : V) (f g : Age G)
    (hf : ∀ z, f z = ⟪x,L.glow z⟫) (ht : B.score.Test g) :
    L.earning x g = ⟪B.score.vec f, B.score.vec g⟫ - B.score.Q g := by
  have he z : ⟪L.glow z,x⟫ = f z := by rw [hf, real_inner_comm]
  rw [earning, ht.kernel.inner]
  simp only [Logbook.spectral, log, he]
  rfl

variable [SecondCountableTopology G]

private lemma detect {M : Age.Score G} (hm : M.Valid)
    {α : Type} [Fintype α] (f : α → Age G) {cap : ℝ}
    (h : ∀ g : α → Age G, (∀ i, M.Test (g i)) →

      ∑ i, (⟪M.vec (f i), M.vec (g i)⟫ - M.Q (g i)) ≤ cap) :
    ∑ i, M.Q (f i) ≤ cap := by
  choose v hv ht using fun i => mem_closure_iff_seq_limit.mp
    (hm.toSound.dense_compact_tests hm.rich (M.vec (f i)))
  have hlim : Tendsto (fun n => ∑ i, (⟪M.vec (f i), v i n⟫ - ‖v i n‖ ^ 2 / 2))
      atTop (𝓝 (∑ i, M.Q (f i))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    rw [show M.Q (f i) = ⟪M.vec (f i), M.vec (f i)⟫ - ‖M.vec (f i)‖ ^ 2 / 2 by
      rw [real_inner_self_eq_norm_sq, Age.Score.Q]; ring]
    exact (tendsto_const_nhds.inner (ht i)).sub (((ht i).norm.pow 2).div_const _)
  refine le_of_tendsto hlim (.of_forall fun n => ?_)
  choose g hg he using fun i => hv i n
  simp only [← he]
  exact h g (fun i => (hg i).2)

end

theorem ventilate [Law] [Criterion] : Ventilation where
  bound {K} _ _ _ {C R V} _ _ _ {I n A E L S U} h {_} _ b f hf hH hV {cap} hp := by
    refine detect (C.baseScore_valid R) f fun g hg => ?_
    have hg' j i : (C.surface R (n i)).score.Test (C.pull (n i) (g j)) :=
      (C.compatible R _).test (hg j)
    rw [← sub_nonpos, ← neg_add_eq_sub]
    refine h.receipt b ?_ (fun j i => C.pull (n i) (g j)) ?_ _ ?_
    · intro k j
      refine .of_forall fun i => (L i).no_grad _ _ (hf i j) ?_ ?_ k
      · exact (Age.H_pull (hq := C.tr_surjective _) ..).trans (hH j)
      · exact (Age.V_pull (hq := C.tr_surjective _) ..).trans (hV j)
    · intro j
      obtain ⟨c,hc⟩ := (hg j).kernel.bounded
      refine ⟨c,.of_forall fun i => ⟨hg' j i, fun z _ => ?_⟩⟩
      exact le_trans (congrArg abs ((C.compatible R _).K (hg j) z)).le (hc _)
    · filter_upwards [hp] with i hi
      refine add_le_add hi (Finset.sum_le_sum fun j _ => le_of_eq ?_)
      rw [(L i).collect _ _ _ (hf i j) (hg' j i)]
      exact congrArg₂ _ ((C.compatible R _).inner _ _).symm ((C.compatible R _).Q _).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
