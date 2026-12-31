module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Cloth
public import OAI.NumberTheory.Langlands.Needle
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# An imprint of slope profiles in a prism

This interface will be used twice: in entropy and in packets. Single-period
profiles under a row budget have calibrated sizes and preserve joins;
phase-apart pairs have specialized disjointness; and the cluster match
already holds for constant-price needles.

We build here the generic score and specialized point for variable-price
needles ("bends"), with basic sandwich properties. Splitting and
approximation come next.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber

open Real Set

def rate (p M s : ℝ) := p * exp s + M

lemma rate_nonneg {p M} (hp : 0 ≤ p) (hM : 0 ≤ M) (s) : 0 ≤ rate p M s := by
  unfold rate; positivity

lemma rate_mono {p} (hp : 0 ≤ p) (M) : Monotone (rate p M) :=
  fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hp) le_rfl

variable {G L X : Type} [Lattice X] [Ranked X] [BT X] {o : X}
variable [CompleteLattice L] [Ranked L]

structure Imprint (G L : Type) [CompleteLattice L] [Ranked L] (o : X) where
  prism : Prism L o
  mark : StepProfile G → L

namespace Imprint

variable (R : Imprint G L o)

def stroke (x : StepProfile G) (t) := R.mark (x.scale t)
def cue (x : StepProfile G) (T) := (Score.ramp (R.stroke x)).scale T
def lamp (x : StepProfile G) (T) := R.prism.needle (R.stroke x) T
def rect (x : StepProfile G) (T) := R.prism.strip 0 T (R.mark x)

structure Good (P : PhaseData G) (B : ℝ) : Prop where
  valid : P.Valid
  size {x} : Fits P B x → rk (R.mark x) = x.mass
  join {x y} : Fits P B (x ⊔ y) → R.mark (x ⊔ y) = R.mark x ⊔ R.mark y
  apart {x y T} : Fits P B (x ⊔ y) → P.Apart x y → 0 ≤ T →
    R.rect x T ⊓ R.rect y T ≤ o
  match_lamp {l j b c x y} : P.Cluster l j b c x y → b ≤ B →
    R.lamp x (b * c * exp l) = R.lamp y (b * c * exp l)
  /-- Generic lub availability, independent of profiles. -/
  exists_lub (f : ℝ → Score L) : BddAbove (range f) → ∃ z, IsLUB (range f) z

/-- Generic bend score: lub of the tail needles at prices indexed by slope.
The varying price reflects local contact; a constant added price will be
used to recover overlap estimates at all depths. -/
def curve (x : StepProfile G) (p M : ℝ) : Score L :=
  have : Nonempty (Score L) := ⟨0⟩
  Classical.epsilon (IsLUB (range fun s => R.cue (tail x s) (rate p M s)))

def bend (x : StepProfile G) (p M) := R.prism.send (R.curve x p M)

variable {P : PhaseData G} {B : ℝ} {x y : StepProfile G} {a b T U p M : ℝ}

lemma cue_range (x) (hT : 0 ≤ T) : (R.cue x T).InRange 0 T :=
  Score.range_scale_ramp _ hT

lemma sends_lamp [CutOK L] [RankCC X] (x T) : R.prism.Sends (R.cue x T) (R.lamp x T) :=
  R.prism.sends_needle _ _

namespace Good

variable {R} (h : R.Good P B)
include h

lemma mono (hy : Fits P B y) (he : x ≤ y) : R.mark x ≤ R.mark y := by
  have e := sup_eq_right.mpr he
  rw [← sup_eq_right, ← h.join (by rwa [e]), e]

lemma ramp (hx : Fits P B x) : IsRamp (R.stroke x) x.mass := by
  refine ⟨fun _ _ _ ht k =>
    h.mono (hx.mono (scale_le _ ht.2)) (StepProfile.scale_mono le_rfl k), ?_⟩
  intro t ht
  rw [stroke, h.size (hx.mono (scale_le _ ht.2)),
    StepProfile.mass_scale, max_eq_left ht.1, mul_comm]

variable [CutOK L]

lemma cue_mono (hy : Fits P B y) (he : x ≤ y) (hT : 0 ≤ T) (hU : T ≤ U) :
    R.cue x T ≤ R.cue y U := by
  have hp : Score.ramp (R.stroke x) ≤ Score.ramp (R.stroke y) :=
    Score.ramp_mono fun _ ht =>
      h.mono (hy.mono (scale_le _ ht.2.le)) (StepProfile.scale_mono he le_rfl)
  refine (Score.scale_mono hp T).trans ?_
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hU
  rw [cue, Score.scale_add _ hT hv]
  exact le_add_of_nonneg_right (R.cue_range y hv).1

lemma cue_zero (hx : Fits P B (0 : StepProfile G)) (T) : R.cue 0 T = 0 := by
  have hr := h.ramp hx
  have hb : (Score.ramp (R.stroke 0)).gt 0 = ⊥ := by
    rw [← sub_self (1:ℝ), hr.gt ⟨zero_le_one, le_rfl⟩]
    simpa [stroke] using hr.zero
  have e : Score.ramp (R.stroke 0) = 0 := by
    refine le_antisymm ?_ (Score.ramp_nonneg _)
    rw [Score.le_def, Score.zero_def]
    intro t
    rw [Score.ge_constant]
    split
    · exact le_top
    · rw [← hb]
      exact Score.ge_le_gt _ (lt_of_not_ge ‹_›)
  rw [cue, e, Score.zero_scale]

lemma cue_join (hx : Fits P B (x ⊔ y)) (T : ℝ) (hT : 0 ≤ T) :
    R.cue (x ⊔ y) T = R.cue x T ⊔ R.cue y T := by
  have eq : Score.ramp (R.stroke (x ⊔ y)) =
      Score.ramp (R.stroke x ⊔ R.stroke y) := by
    apply Score.ramp_congr
    intro t ht
    have ee : (x ⊔ y).scale t = x.scale t ⊔ y.scale t := by
      ext s g
      exact mul_max_of_nonneg _ _ (le_max_right _ _)
    rw [stroke, ee]
    exact h.join (by rw [← ee]; exact hx.mono (scale_le _ ht.2.le))
  unfold cue
  rw [eq, Score.ramp_sup]
  rcases hT.lt_or_eq with k|k
  · ext
    simp [Score.ge_scale _ k]
  · simp [← k]

variable (hp : 0 ≤ p) (hM : 0 ≤ M)
include hp hM

private lemma curve_bound (hx : Fits P B x) (hs : x.support ≤ Band.Ico a b) :
    R.cue x (rate p M b) ∈ upperBounds (range fun s => R.cue (tail x s) (rate p M s)) := by
  rintro _ ⟨s, rfl⟩
  dsimp only
  rcases le_total s b with k|k
  · exact h.cue_mono hx (tail_le x s) (rate_nonneg hp hM s) (rate_mono hp _ k)
  · rw [tail_zero hs k, h.cue_zero (hx.mono bot_le)]
    exact (R.cue_range x (rate_nonneg hp hM b)).1

lemma lub_curve (hx : Fits P B x) :
    IsLUB (range fun s => R.cue (tail x s) (rate p M s)) (R.curve x p M) :=
  Classical.epsilon_spec
    (h.exists_lub _ ⟨_, curve_bound h hp hM hx x.support.le_hull⟩)

lemma le_curve (hx : Fits P B x) (s) :
    R.cue (tail x s) (rate p M s) ≤ R.curve x p M :=
  (h.lub_curve hp hM hx).1 (mem_range_self s)

lemma curve_le (hx : Fits P B x) (hs : x.support ≤ Band.Ico a b) :
    R.curve x p M ≤ R.cue x (rate p M b) :=
  (h.lub_curve hp hM hx).2 (curve_bound h hp hM hx hs)

lemma curve_range (hx : Fits P B x) (hs : x.support ≤ Band.Ico a b) :
    (R.curve x p M).InRange 0 (rate p M b) :=
  ⟨(R.cue_range _ (rate_nonneg hp hM a)).1.trans (h.le_curve hp hM hx a),
    (h.curve_le hp hM hx hs).trans (R.cue_range _ (rate_nonneg hp hM b)).2⟩

lemma curve_nonneg (hx : Fits P B x) : 0 ≤ R.curve x p M :=
  (h.curve_range hp hM hx x.support.le_hull).1

lemma curve_bounded (hx : Fits P B x) : (R.curve x p M).Bounded :=
  (h.curve_range hp hM hx x.support.le_hull).bounded

lemma curve_mono (hy : Fits P B y) (he : x ≤ y) :
    R.curve x p M ≤ R.curve y p M := by
  apply (h.lub_curve hp hM (hy.mono he)).2
  rintro _ ⟨s, rfl⟩
  exact (h.cue_mono (hy.mono (tail_le y s)) (tail_mono he s)
    (rate_nonneg hp hM s) le_rfl).trans (h.le_curve hp hM hy s)

lemma curve_join (hx : Fits P B (x ⊔ y)) :
    R.curve (x ⊔ y) p M = R.curve x p M ⊔ R.curve y p M := by
  refine le_antisymm ((h.lub_curve hp hM hx).2 ?_)
    (sup_le (h.curve_mono hp hM hx le_sup_left) (h.curve_mono hp hM hx le_sup_right))
  rintro _ ⟨s, rfl⟩
  dsimp only
  have k := hx.mono (tail_le _ s)
  rw [tail_join] at k ⊢
  rw [h.cue_join k _ (rate_nonneg hp hM s)]
  exact sup_le_sup (h.le_curve hp hM (hx.mono le_sup_left) s)
    (h.le_curve hp hM (hx.mono le_sup_right) s)

variable [RankCC X]

lemma sends (hx : Fits P B x) : R.prism.Sends (R.curve x p M) (R.bend x p M) :=
  R.prism.sends_bounded (h.curve_bounded hp hM hx)

lemma bend_floor (hx : Fits P B x) : o ≤ R.bend x p M := by
  simpa only [shift_zero] using
    ((h.sends hp hM hx).bounds (h.curve_range hp hM hx x.support.le_hull)).1

lemma bend_gen (hx : Fits P B x) (s) :
    R.lamp (tail x s) (rate p M s) ≤ R.bend x p M :=
  (R.sends_lamp _ _).mono (h.sends hp hM hx) (h.le_curve hp hM hx s)

lemma bend_lower (hx : Fits P B x) (hs : x.support ≤ Band.Ico a b) :
    R.lamp x (rate p M a) ≤ R.bend x p M := by
  simpa only [tail_eq hs] using h.bend_gen hp hM hx a

lemma bend_upper (hx : Fits P B x) (hs : x.support ≤ Band.Ico a b) :
    R.bend x p M ≤ R.lamp x (rate p M b) :=
  (h.sends hp hM hx).mono (R.sends_lamp _ _) (h.curve_le hp hM hx hs)

end Good
end Imprint

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber
