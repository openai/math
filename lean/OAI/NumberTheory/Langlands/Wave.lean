module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Blends

public import OAI.NumberTheory.Langlands.Search.Output
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver
public import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Pulling back search signals
-/

noncomputable section
set_option autoImplicit false

open Filter hiding map_top map_sup map_inf
open MeasureTheory

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Probability.Langlands

open Search

variable {I : Type} {U : UFrame I}
    {L O M : Type} {X : I → Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice O] [Ranked O] [CutOK O]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [∀ i, CompleteLattice (X i)] [∀ i, Ranked (X i)] [∀ i, CutOK (X i)]
    {src : (∀ i, Score (X i)) → Score O}
    {sig : (∀ i, Score (X i)) → Score M}
    {u : ∀ i, RankHom L (X i)} {l : RankHom L O}

public theorem repeated_bounded {f : Score L} (hf : f.Bounded) :
    U.SBounded (fun i => (u i).mapScore f) := by
  obtain ⟨a,b,hf⟩ := hf
  exact ⟨a,b,.of_forall fun i => hf.mapScore _⟩

private theorem call_zero (f : Score L) : callPayoff f.law 0 = (f ⊔ 0).mean := by
  rw [callPayoff, (f.realizes.sup f.grid.realizes_zero).mean, Score.law_grid]
  simp only [sub_zero]

omit [CutOK L] in
private theorem call_nonneg (f : Score L) (a) : 0 ≤ callPayoff f.law a :=
  integral_nonneg fun _ => le_max_right _ _

public theorem _root_.OAI.NumberTheory.Langlands.Search.Split.mapScore {f : Score L} (hf : Split f) (u : RankHom L M) :
    Split (u.mapScore f) := by
  intro t ε hε
  obtain ⟨δ, hδ, hm⟩ : ∃ δ > 0, u.scale * δ < ε := by
    rcases u.scale_nonneg.eq_or_lt with h|h
    · exact ⟨1, one_pos, by simpa [← h]⟩
    obtain ⟨δ, hδ, hm⟩ := exists_between (div_pos hε h)
    exact ⟨δ, hδ, (lt_div_iff₀' h).mp hm⟩
  obtain ⟨v, h⟩ := hf t δ hδ
  refine ⟨u v, ?_⟩
  rw [RankHom.ge_mapScore, ← map_inf, ← map_sup, ← map_top u.toBoundedLatticeHom,
    u.rk_apply, u.gap_apply, ← mul_add]
  exact (mul_le_mul_of_nonneg_left h.le u.scale_nonneg).trans_lt hm

private theorem add_law (f g : Score L) :
    (f+g).law = (f.pairLaw g).map (fun p => p.1 + p.2) := by
  rw [((f.realizes_fst g).add (f.realizes_snd g)).law, Score.law_pairGrid]

public theorem receiver_of_signal
    (hs : SearchSignal U src sig)
    (hl : 0 < l.scale)
    (eq : ∀ f : Score L, src (fun i => (u i).mapScore f) = l.mapScore f) :
    ∃ R : Receiver L M, R.pair.ratio = l.scale ∧ (∀ d, R.pair.Blends d) ∧
      (∀ f, R.sig f = sig (fun i => (u i).mapScore f)) ∧
      ∀ f : Score L, f.Bounded → Good U src sig (fun i => (u i).mapScore f) → R.Clear f := by
  let z (f : Score L) (i) := (u i).mapScore f
  have bz {f} (hf : Score.Bounded f) : U.SBounded (z f) := repeated_bounded hf
  have src' (f) : src (z f) = l.mapScore f := eq f
  have mean (f) : (src (z f)).mean = l.scale * f.mean := by rw [src', RankHom.mean_mapScore]
  have sj (f g) : z (f ⊔ g) = z f ⊔ z g := funext fun i => RankHom.mapScore_sup ..
  have b_sig {f} (hf : Score.Bounded f) : (sig (z f)).Bounded := by
    obtain ⟨a,b,h⟩ := bz hf
    exact ⟨a,b,hs.range h⟩
  let P : ScorePair L M := {
    ratio := l.scale
    pos := hl
    rel := fun f g => f.Bounded ∧ Good U src sig (z f) ∧ g = sig (z f)
    bounded_left := fun h => h.1
    const := by
      intro a
      have : z (.constant a) = fun _ => .constant a :=
        funext fun i => RankHom.mapScore_constant ..
      rw [this, hs.constant]
      exact ⟨Score.bounded_constant _, hs.good_constant _, rfl⟩
    shift_rel := by
      rintro f _ ⟨bf,hf,rfl⟩ a
      have : z (f.addConst a) = fun i => (z f i).addConst a :=
        funext fun i => RankHom.mapScore_addConst ..
      rw [this, hs.addConst hf.bounded]
      exact ⟨bf.addConst a, hs.good_addConst hf _, rfl⟩
    scale_rel := by
      rintro f _ ⟨bf,hf,rfl⟩ a
      have : z (f.scale a) = fun i => (z f i).scale a :=
        funext fun i => RankHom.mapScore_scale ..
      rw [this, hs.scale hf.bounded]
      exact ⟨bf.scale a, hs.good_scale hf _, rfl⟩
    sup_rel := by
      rintro f _ g _ ⟨bf,hf,rfl⟩ ⟨bg,hg,rfl⟩
      rw [sj, hs.sup hf hg]
      exact ⟨bf.sup bg, hs.good_sup hf hg, rfl⟩
    rank_gt := by
      rintro f _ ⟨_,hf,rfl⟩ t
      rw [← Score.law_real_Ioi, hf.law, src', Score.law_real_Ioi,
        RankHom.gt_mapScore, RankHom.rk_apply]
  }
  have bl d : P.Blends d := by
    rintro f _ g _ ⟨bf,hf,rfl⟩ ⟨bg,hg,rfl⟩ hp _
    have e : z (f+g) = z f + z g := funext fun i => RankHom.mapScore_add ..
    have add : sig (z (f+g)) = sig (z f) + sig (z g) := by rw [e, hs.add hf hg]
    have b := bf.add bg
    refine ⟨b, ⟨bz b, ?_, ?_⟩, add.symm⟩
    · rw [add, add_law, hs.pair hf hg, src', src', src', RankHom.mapScore_add, add_law]
    · exact fun hk => hs.mono (bz b) hk (.of_forall fun i => hp.mapScore _)
  refine ⟨⟨P, fun f => sig (z f), fun h => h.2.2, ?_, ?_, ?_⟩, rfl, bl, fun _ => rfl,
    fun f hbf hf => ⟨hbf,hf,rfl⟩⟩
  · intro d f hf _ hc
    refine ⟨_, hf, hs.good_approx (bz hf) ?_, rfl⟩
    intro a ha
    rw [mean, ← div_lt_iff₀' hl] at ha
    obtain ⟨g, ⟨_,hg⟩, hgf, ha⟩ := hc _ ha
    refine ⟨_, hg.2.1, .of_forall fun i => (u i).mapScore_mono hgf, ?_⟩
    rwa [mean, ← div_lt_iff₀' hl]
  · intro f hf
    refine ⟨hf, b_sig hf, ?_, ?_⟩
    · have h := hs.call (bz hf) 0
      rw [call_zero, call_zero, src', ← RankHom.mapScore_zero l, ← RankHom.mapScore_sup,
        RankHom.mean_mapScore] at h
      exact h
    · rintro g _ ⟨bg,_,rfl⟩
      have h := hs.tests (bz hf) (bz bg) 0
      rw [call_zero, ← sj, mean] at h
      exact h
  · intro f hf
    obtain ⟨_,b,_,hb⟩ := b_sig hf
    have h := hs.tests (bz hf) (bz hf) b
    rw [inf_eq_left.mpr hb, sup_idem, mean] at h
    exact (le_add_of_nonneg_right (call_nonneg ..)).trans h

end OAI.NumberTheory.Langlands.ArithmeticIntersections
