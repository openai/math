module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.TableBand
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.Adjoin
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Bracketing an adjoined flag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open GaloisReciprocity

variable {K : Sky} {S : Static} {F : Surface K S}
  {X Y : Shape K} {ι : Type} [Fintype ι]
  {A B : Alphabet}

section
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (f g : Score L) (t : ℝ)

theorem band_add (s : ℝ) :
    Band (f.ge (t - s)) ((f + g).ge t) (g.ge s) (g.ge s) := by
  have hf := f.realizes_fst g
  have hg := f.realizes_snd g
  rw [Band, ← hf.cut_ge, ← hg.cut_ge, ← (hf.add hg).cut_ge,
    ← Grid.cut_inter _ (hf.event_ge _) (hg.event_ge _),
    ← Grid.cut_union _ (hf.event_ge _) (hg.event_ge _)]
  constructor
  · exact Grid.cut_mono _ ((hf.event_ge _).inter (hg.event_ge _)) ((hf.add hg).event_ge _)
      (fun p h ↦ show t ≤ p.1 + p.2 from
        (sub_le_iff_le_add.mp (show t-s ≤ p.1 from h.1)).trans (add_le_add le_rfl h.2))
  · refine Grid.cut_mono _ ((hf.add hg).event_ge _) ((hf.event_ge _).union (hg.event_ge _))
      (fun p h ↦ ?_)
    rcases le_total s p.2 with e|e
    · exact .inr e
    · exact .inl (sub_le_iff_le_add.mpr (le_trans h (add_le_add le_rfl e)))

theorem le_add_ge {x : L} (h : ∀ s, x ≤ f.ge (t - s) ⊔ g.ge s) : x ≤ (f + g).ge t := by
  have hf := f.realizes_fst g
  have hg := f.realizes_snd g
  let q (s : ℚ) := {p : ℝ × ℝ | t - s ≤ p.1} ∪ {p | (s:ℝ) ≤ p.2}
  have e : {p : ℝ × ℝ | t ≤ p.1 + p.2} = ⋂ s, q s := by
    ext p
    simp only [q, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union]
    constructor
    · intro h s
      refine Or.imp_left (fun h' ↦ sub_le_iff_le_add.mpr (h.trans
        (add_le_add le_rfl h'))) (le_total p.2 _)
    · intro h
      by_contra! e
      obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (show p.2 < t - p.1 by linarith)
      exact (h s).elim (by intro c; linarith) hs.not_ge
  rw [← (hf.add hg).cut_ge, e,
    Grid.cut_iInter _ (fun _ ↦ (hf.event_ge _).union (hg.event_ge _))]
  refine le_iInf (fun s ↦ ?_)
  rw [Grid.cut_union _ (hf.event_ge _) (hg.event_ge _), hf.cut_ge, hg.cut_ge]
  exact h s

private theorem stable_add (w : RankHom L L)
    (h : ∀ t s u : ℝ, w (f.ge (t - s) ⊓ g.ge s) ≤ f.ge (t - u) ⊔ g.ge u) :
    w ((f + g).ge t) ≤ (f + g).ge t := by
  rw [Score.ge_eq_iInf_gt]
  refine le_iInf₂ (fun s e ↦ (w.monotone (iInf₂_le s e)).trans ?_)
  nth_rw 1 [Score.gt_add]
  rw [w.map_iSup]
  refine iSup_le (fun p ↦ ?_)
  rw [w.map_iSup]
  refine iSup_le (fun he ↦ (le_add_ge f g (p.1 + p.2) (fun u ↦ ?_)).trans
    ((f + g).ge_le_gt he))
  simpa only [add_sub_cancel_right] using h (p.1 + p.2) p.2 u

end

theorem twin_adjoin (W : Screen S) (f : W.Flag A) (g : S.Flag B) (t s : ℝ) :
    TwinBand W (f.ge (t - s)) ((W.adjoin f g).ge t) (g.ge s) (g.ge s) := by
  rw [TwinBand, W.st_push]
  exact band_add (W.run (.left A B) f).toScore (W.run (.right A B) (W.play g)).toScore t s

/-- To prove invariance of an adjoined score, it suffices to produce
invariant cuts mimicking its bracketing property at two thresholds. -/
theorem stable_adjoin (W : Screen S) (f : W.Flag A) (g : S.Flag B)
    (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port (A.prod B) (A.prod B))
    (h : ∀ t s u : ℝ, ∃ y : W.Cut (A.prod B), W.push p y = y ∧
      TwinBand W (f.ge (t - s)) y (g.ge s) (g.ge s) ∧
      TwinBand W (f.ge (t - u)) y (g.ge u) (g.ge u)) :
    W.run p (W.adjoin f g) = W.adjoin f g := by
  refine Score2.ext (funext (fun t₀ ↦ eq_of_le_of_rk_ge ?_ (W.rk_push p _).ge))
  refine stable_add (W.run (.left A B) f).toScore (W.run (.right A B) (W.play g)).toScore
    t₀ (W.pushHom p) ?_
  intro t s u
  obtain ⟨y, hy, lo, hi⟩ := h t s u
  rw [TwinBand, W.st_push] at lo hi
  exact ((W.pushHom p).monotone lo.1).trans (hy.le.trans hi.2)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
