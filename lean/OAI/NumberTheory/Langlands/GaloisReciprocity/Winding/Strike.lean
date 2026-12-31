module

public import OAI.NumberTheory.Langlands.ScorePieceRead
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Envelope
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Dial

/-!
# Clipped strike path

Pieces are antitone continuous along strikes (for positive κ).
Also age scores dial on clear marker grids.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price _root_.MeasureTheory
open scoped RankMetric

variable {G : Type} {c : G → ℝ} {κ : ℝ}

/-- Age function for winding pieces. -/
def clip (c : G → ℝ) (κ z : ℝ) (g : G) (t : ℝ) : ℝ := c g * sel κ z t

lemma monotone_clip (hc : 0 ≤ c) (hκ : 0 ≤ κ) (z : ℝ) (g : G) : Monotone (clip c κ z g) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (sel_monotone hκ z h) (hc g)

lemma clip_mem (hc : 0 ≤ c) (z : ℝ) (g : G) (t : ℝ) : clip c κ z g t ∈ Set.Icc 0 (c g) :=
  ⟨mul_nonneg (hc g) (sel_mem ..).1, mul_le_of_le_one_right (hc g) (sel_mem ..).2⟩

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

def clipScore (M : G → Score2 L) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (z : ℝ) (g : G) : Score L :=
  (M g).toScore.map _ (monotone_clip hc hκ z g)

lemma realizes_clip (M : G → Score2 L) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (z : ℝ) (g : G) :
    (M g).toScore.grid.Realizes (clipScore M hc hκ z g) (clip c κ z g) :=
  (M g).toScore.realizes.map _ _

lemma clipScore_range (M : G → Score2 L) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (z : ℝ) (g : G) :
    (clipScore M hc hκ z g).InRange 0 (c g) :=
  ((realizes_clip M hc hκ z g).inRange_iff ..).mpr (.of_forall (clip_mem hc z g))

lemma clipScore_antitone (M : G → Score2 L) (hc : 0 ≤ c) (hκ : 0 ≤ κ) :
    Antitone (clipScore M hc hκ) := by
  intro z z' hz g
  exact ((realizes_clip M hc hκ z' g).le_iff (realizes_clip ..)).mpr (.of_forall fun t =>
    mul_le_mul_of_nonneg_left (sel_antitone hκ t hz) (hc g))

lemma clipScore_continuous_mean (M : G → Score2 L) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (g : G) : Continuous (fun z => (clipScore M hc hκ z g).mean) := by
  simp_rw [(realizes_clip _ _ _ _ _).mean]
  refine continuous_of_dominated
    (fun z => (realizes_clip M hc hκ z g).meas.aestronglyMeasurable)
    (fun z => .of_forall fun t => ?_) (integrable_const (c g))
    (.of_forall fun t => by unfold clip sel; fun_prop)
  rw [Real.norm_eq_abs, abs_of_nonneg (clip_mem hc z g t).1]
  exact (clip_mem hc z g t).2

variable {R : Arith} [R.Coherent] {X Y : R.Bundle} {M : G → Score2 Y.Cut}

lemma dial_clip (hy : Y.Neutral) (hm : ∀ g, Y.ClearRay (M g).toScore)
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) (z : ℝ) :
    Dial Y c (clipScore M hc hκ z) where
  clear g := (hm g).map hy _ _
  range _ := clipScore_range ..

variable [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {P : Profile G → X.Cut} {b : ℝ} {I : FBand b} {r w : ℝ} (hs : IsSlots X r w P)

/-- Pieces along the strike path. -/
def strike (X Y : R.Bundle) (P : Profile G → X.Cut) (I : FBand b)
    (M : G → Score2 Y.Cut) (c : G → ℝ) (κ z : ℝ) : G → (X.tensor Y).Cut :=
  pieces X Y P I (clip c κ z) M

include hs

lemma strike_eq (hc : 0 ≤ c) (hκ : 0 ≤ κ) (z : ℝ) :
    strike X Y P I M c κ z = scorePieces X Y P I (clipScore M hc hκ z) :=
  funext fun _ => piece_eq_scorePiece hs I _ (monotone_clip hc hκ z _) _

lemma strike_antitone (hc : 0 ≤ c) (hκ : 0 ≤ κ) :
    Antitone (strike X Y P I M c κ) := by
  intro z z' hz
  rw [strike_eq hs hc hκ, strike_eq hs hc hκ]
  exact fun g => monotone_scorePiece _ _ _ _ g (clipScore_antitone M hc hκ hz g)

lemma rk_strike (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hw : (coat I c).mass ≤ w) (z : ℝ) :
    rk (⨆ g, strike X Y P I M c κ z g) =
      r * (I.len / Nat.card G) * ∑ g, (clipScore M hc hκ z g).mean := by
  rw [strike_eq hs hc hκ]
  exact rk_scorePieces hs hw (clipScore_range M hc hκ z)

lemma strike_continuous (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hw : (coat I c).mass ≤ w) :
    Continuous (fun z => ⨆ g, strike X Y P I M c κ z g) := by
  let f z := ⨆ g, strike X Y P I M c κ z g
  have ha : Antitone f := fun _ _ h => iSup_mono (strike_antitone hs hc hκ h)
  have hr : Continuous (fun z => rk (f z)) := by
    simp only [f, rk_strike hs hc hκ hw]
    exact continuous_const.mul (continuous_finsetSum _ fun g _ => clipScore_continuous_mean ..)
  have he (x y) : dist (f x) (f y) = dist (rk (f x)) (rk (f y)) := by
    wlog h : y ≤ x generalizing x y
    · rw [dist_comm, this _ _ (not_le.mp h).le, dist_comm]
    rw [dist_comm _ (rk _), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (rk_mono (ha h)))]
    exact rdist_of_le (ha h)
  change Continuous f
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp_rw [he]
  exact tendsto_iff_dist_tendsto_zero.mp (hr.tendsto z)

lemma wind_eq_strike (C : Set G) (a κ z : ℝ) :
    wind X Y P I C M a κ z = ⨆ g, strike X Y P I M (C.indicator (fun _ => a)) κ z g := by
  rw [wind]
  refine iSup_congr fun g => ?_
  by_cases hg : g ∈ C
  · simp only [hg,iSup_true,strike,pieces]
    unfold clip
    simp [hg]
  · simp only [hg,iSup_false,strike,pieces]
    have : clip (C.indicator (fun _ => a)) κ z g = fun _ => 0 := funext fun _ => by simp [clip,hg]
    rw [this,piece_const,stamp_zero,hs.slot_zero]
    simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
