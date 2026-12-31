module

public import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# L1 contraction for addition of scores
-/

public section

namespace OAI.NumberTheory.Langlands.Score

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {F G H : Score L}

theorem d1_via_sup_mean (hf : F.L1) (hg : G.L1) :
    F.d1 G = (F ⊔ G).mean - F.mean + ((F ⊔ G).mean - G.mean) := by
  have rf := F.realizes_fst G
  have rg := F.realizes_snd G
  have s := (rf.sup rg).integrable (hf.sup hg)
  have f := rf.integrable hf
  have g := rg.integrable hg
  rw [rf.d1 rg, (rf.sup rg).mean, rf.mean, rg.mean, ←integral_sub s f,
    ←integral_sub s g]
  refine Eq.trans ?_ (integral_add (s.sub f) (s.sub g))
  refine integral_congr_ae (.of_forall ?_)
  rintro ⟨x,y⟩
  change |x-y| = max x y - x + (max x y - y)
  rcases le_total x y with h|h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem d1_contract_add (hf : F.L1) (hg : G.L1) (hh : H.L1) :
    (F+H).d1 (G+H) ≤ F.d1 G := by
  have b : (F+H) ⊔ (G+H) ≤ (F ⊔ G) + H :=
    sup_le (add_le_add le_sup_left le_rfl) (add_le_add le_sup_right le_rfl)
  have t := mean_monotone ((hf.add hh).sup (hg.add hh)) ((hf.sup hg).add hh) b
  rw [mean_add (hf.sup hg) hh] at t
  rw [d1_via_sup_mean (hf.add hh) (hg.add hh), d1_via_sup_mean hf hg,
    mean_add hf hh,mean_add hg hh]
  linarith only [t]

end OAI.NumberTheory.Langlands.Score
