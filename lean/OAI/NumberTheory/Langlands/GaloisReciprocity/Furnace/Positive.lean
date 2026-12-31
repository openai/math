module

public import OAI.MeasureTheory.Langlands.AddsTo
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
# Integrating on a range of levels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open MeasureTheory.Langlands
open _root_.MeasureTheory Set

abbrev unitVol := volume.restrict (Ioc (0 : ℝ) 1)

theorem adds_const (x : ℝ) : AddsTo unitVol (fun _ => x) x := by
  simpa [unitVol, Measure.real] using AddsTo.const unitVol x

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem adds_pair (F : Score2 L) {G : Score2 L} (hg : G.InRange 0 1) :
    AddsTo unitVol (fun t => F.pair (Score2.ind (G.ge t))) (F.pair G) := by
  obtain ⟨h,e⟩ := F.l2.pair_by_layer G.l2
  have v : AddsTo volume (F.pairLayer G) (F.pair G) := ⟨h,e.symm⟩
  refine AddsTo.of_indicator measurableSet_Ioc (v.congr fun t => ?_)
  unfold Score.pairLayer
  by_cases ht : t ≤ 0
  · have : G.ge t = ⊤ := top_unique (by simpa [ht] using hg.1 t)
    rw [this, Score.pair_ind_top, ite_eq_left ht, sub_self, indicator_of_notMem
      (show t ∉ Ioc 0 1 from fun h => ht.not_gt h.1)]
  rw [ite_eq_right ht, sub_zero]
  by_cases hb : t ≤ 1
  · rw [indicator_of_mem (show t ∈ Ioc 0 1 from ⟨not_le.mp ht,hb⟩)]
    rfl
  · have : G.ge t = ⊥ := bot_unique (by simpa [hb] using hg.2 t)
    rw [this, Score.pair_ind_bot, indicator_of_notMem
      (show t ∉ Ioc 0 1 from fun h => hb h.2)]

theorem adds_pair_ind (x : L) {F : Score2 L} (h : F.InRange 0 1) :
    AddsTo unitVol (fun t => rk (x ⊓ F.ge t)) ((Score2.ind x).pair F) :=
  (adds_pair _ h).congr fun _ => Score.ind_pair_ind ..

theorem adds_rank {F : Score2 L} (h : F.InRange 0 1) :
    AddsTo unitVol (fun t => rk (F.ge t)) F.mean := by
  rw [← Score.pair_ind_top, Score.pair_comm]
  simpa only [top_inf_eq, Score2.ind] using adds_pair_ind ⊤ h

def bound (a b : ℝ) (F : Score2 L) : Score2 L :=
  F ⊓ Score2.constant b ⊔ Score2.constant a

theorem adds_d1 (a b : ℝ) (F G : Score2 L) :
    AddsTo (volume.restrict (Ioc a b)) (fun t => rdist (F.ge t) (G.ge t))
      ((bound a b F).d1 (bound a b G)) := by
  let U := bound a b F
  let V := bound a b G
  have h : AddsTo volume (fun t => rdist (U.ge t) (V.ge t)) (U.d1 V) :=
    ⟨Score.integrable_rdist_ge U.l2.l1 V.l2.l1, (Score.d1_eq_integral ..).symm⟩
  refine AddsTo.of_indicator measurableSet_Ioc (h.congr fun t => ?_)
  have f (X : Score2 L) : (bound a b X).ge t =
      (X.ge t ⊓ (if t ≤ b then ⊤ else ⊥) ⊔ (if t ≤ a then ⊤ else ⊥)) := by
    change (X.toScore ⊓ Score.constant b ⊔ Score.constant a).ge t = _
    rw [Score.ge_sup, Score.ge_inf, Score.ge_constant, Score.ge_constant]
  rw [f,f]
  split_ifs <;> simp [Set.indicator, mem_Ioc, *]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
