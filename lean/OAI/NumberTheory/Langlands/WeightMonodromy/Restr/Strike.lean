module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Setting
public import OAI.NumberTheory.Langlands.Needle
import OAI.NumberTheory.Langlands.PhaseFold
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid
import OAI.NumberTheory.Langlands.Win.Room.WinRoomBasic

/-!
# Contacts and prism cues

Comparison at a fixed height is precisely prefix-matching of specialized cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open Real Set Fold

/-- Prism criterion in terms of windows. -/
lemma Packet.needle_eq_iff {V : Type} {n : V → ℝ} {R : AR n} {s : R.Stationary}
    {v : V} {X : R.C} (Q : R.Room s v X)
    {p q : ℝ → Sb (R.gen X)} {m k T}
    (hp : IsRamp p m) (hq : IsRamp q k) (hT : 0 ≤ T) :
    Q.prism.needle p T = Q.prism.needle q T ↔
      Match (fun t => R.sp v (p t)) (fun t => R.sp v (q t)) T := by
  rw [le_antisymm_iff, Q.prism.needle_le_iff hp hq hT, Q.prism.needle_le_iff hq hp hT]
  simp only [AR.Room.prism_strip, Win.Room.lift_le, Match, forall_and]

variable {K P : GField}

namespace Request

variable (r : Request K P) (v : FinPlace P)

lemma label_valid : (r.phase v).Valid := FinPlace.phaseData_valid _

lemma label_L : (r.phase v).L = logPrime v.p :=
  congrArg logPrime (v.p_restrict (GField.incl r.le))

lemma scale_fits {x D} (hx : (r.phase v).cost x ≤ D) {t : ℝ} (ht : t ≤ 1) :
    (r.phase v).cost (x.scale t) ≤ D :=
  ((r.phase v).cost_mono (r.label_valid v).L_pos
    ((StepProfile.scale_mono le_rfl ht).trans_eq x.scale_one)).trans hx

end Request

namespace Packet.Press

variable {r : Request K P} (s : Press r)

/-- Generic stroke of a digit. -/
def digitStroke (D) (q : Nat.Primes) (w t : ℝ) :=
  s.desk.digit K r.anchor D q (t * w)

namespace Law

variable {s} (h : s.Law)
include h

lemma ramp_digit {w D : ℝ} (hw : 0 ≤ w) (hk : w ≤ D) (q) :
    IsRamp (s.digitStroke D q w) (K.d * w) := by
  have laws := h.desk.digits K r.anchor
  refine ⟨fun _ _ _ _ ht => laws.mono_digit D q (mul_le_mul_of_nonneg_right ht hw), ?_⟩
  intro t ht
  have ht' : t * w ≤ D := (mul_le_of_le_one_left hw ht.2).trans hk
  rw [digitStroke, Sb.rk_eq, laws.len_digit, min_eq_right ht',
    max_eq_left (mul_nonneg ht.1 hw)]
  ring

lemma mono_mark (D) : Monotone (s.ink.mark D) := by
  intro x y hxy
  rw [← sup_eq_right, ← h.paint.join, sup_eq_right.mpr hxy]

variable {D : ℝ} {v : FinPlace P} {x y : StepProfile K.G}

private lemma fits (hx : (r.phase v).cost x ≤ D) : (s.canvas v).phase.cost x ≤ D := by
  rwa [h.phase]

lemma rk_mark (hx : (r.phase v).cost x ≤ D) : rk (s.ink.mark D x) = x.mass :=
  (h.paint.paints v).len (fits h hx)

lemma sp_mark (hx : (r.phase v).cost x ≤ D) :
    s.R.sp v (s.ink.mark D x) = (s.canvas v).rect D x :=
  (h.paint.paints v).sp (fits h hx)

lemma ramp_mark (hx : (r.phase v).cost x ≤ D) :
    IsRamp (s.ink.stroke D x) x.mass := by
  refine ⟨fun _ _ _ _ ht => h.mono_mark _ (StepProfile.scale_mono le_rfl ht), ?_⟩
  intro t ht
  rw [Ink.stroke, h.rk_mark (r.scale_fits v hx ht.2),
    StepProfile.mass_scale, max_eq_left ht.1, mul_comm]

lemma sp_stroke (hx : (r.phase v).cost x ≤ D) {t} (ht : t ≤ 1) :
    s.R.sp v (s.ink.stroke D x t) = (s.canvas v).rect D (x.scale t) :=
  h.sp_mark (r.scale_fits v hx ht)

lemma cluster_needle {l j b c} (hk : (r.phase v).Cluster l j b c x y)
    (hx : (r.phase v).cost x ≤ D) (hy : (r.phase v).cost y ≤ D) :
    (s.prism D v).needle (s.ink.stroke D x) (b * c * exp l) =
      (s.prism D v).needle (s.ink.stroke D y) (b * c * exp l) := by
  have ht : 0 ≤ b * c * exp l :=
    mul_nonneg (mul_nonneg hk.left.nonneg hk.nonneg) (exp_pos _).le
  apply (needle_eq_iff _ (h.ramp_mark hx) (h.ramp_mark hy) ht).mpr
  intro i k hi hij hj a z hw
  dsimp only
  rw [h.sp_stroke hx (hij.trans hj), h.sp_stroke hy hj,
    h.sp_stroke hy (hij.trans hj), h.sp_stroke hx hj]
  exact (h.contact v).cluster (j := j) (by rwa [h.phase]) (fits h hx) (fits h hy)
    i k hi hij hj a z hw

lemma digit_needle {b l} (hb : 0 ≤ b) (hf : (r.phase v).Full b x) (hl : x.Above l)
    (hx : (r.phase v).cost x ≤ D)
    {w : ℝ} (e : b * ((r.phase v).L / (r.phase v).e) = w) (hw : w ≤ D) :
    (s.prism D v).needle (s.ink.stroke D x) (w * exp l) =
      (s.prism D v).needle (s.digitStroke D v.p w) (w * exp l) := by
  have hn : 0 ≤ w := e ▸ mul_nonneg hb (div_nonneg (r.label_valid v).L_pos.le (Nat.cast_nonneg _))
  apply (needle_eq_iff _ (h.ramp_mark hx) (h.ramp_digit hn hw v.p)
    (mul_nonneg hn (exp_pos l).le)).mpr
  intro i k hi hij hj a z hwidth
  dsimp only
  rw [h.sp_stroke hx (hij.trans hj), h.sp_stroke hx hj]
  have hm := (h.contact v).digit hb (by rwa [h.phase]) hl (fits h hx)
  rw [h.phase, e] at hm
  exact hm i k hi hij hj a z hwidth

end Law
end Packet.Press
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
