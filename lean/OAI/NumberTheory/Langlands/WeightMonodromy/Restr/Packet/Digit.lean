module

public import OAI.NumberTheory.Langlands.Dye
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Meters
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.RampLevels
import OAI.NumberTheory.Langlands.AR.Maps

/-!
# Calibration of root digit cuts

By solar aliases with admitted profiles we recognize all digit cues;
their levels correspond exactly through calibration.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Thick Set

lemma degree_pack {V : Type} {n : V → ℝ} {R : AR n} (hr : R.Flat)
    {x : R.C} {f : Nat.Primes → ℝ → Sb (R.gen x)} (hf : ∀ q w, R.d _ (f q w) = 0)
    (δ : Digits) : R.d _ (pack f δ) = 0 := by
  unfold pack
  induction δ.support using Finset.induction with
  | empty => simp
  | insert q s _ ih =>
    rw [Finset.sup_insert]
    exact hr.d_sup_zero (hf ..) ih

def whistle {L : Type*} [CompleteLattice L] (f : Nat.Primes → ℝ → L) (q) (w : ℝ) :=
  Score.ramp (fun t => f q (t*w))

variable {K P : GField} {r : Request K P} (s : Press r) (D : ℝ) {Ω : Type}

abbrev Press.hand := s.desk.digit K r.anchor D

variable {s D}

namespace Press.Law

variable (h : s.Law)
include h

lemma zero_hand (q w) : s.R.d _ (s.hand D q w) = 0 :=
  h.flat.d_push_zero _ (h.flat.d_top _)

lemma level (q) {w} (hw : w ∈ Icc 0 D) (a : ℝ) :
    let b := (whistle (s.hand D) q w).ge a
    s.R.d _ b = 0 ∧ ∃ v, IsCompl b v := by
  let f := whistle (s.hand D) q w
  change s.R.d _ (f.ge a) = 0 ∧ _
  rcases le_or_gt a 0 with ha|ha
  · have e : f.ge a = ⊤ :=
      (Score.ge_eq_top ..).mpr ((Score.constant_mono ha).trans (Score.ramp_nonneg _))
    rw [e]
    exact ⟨h.flat.d_top _, _, isCompl_top_bot⟩
  rcases lt_or_ge 1 a with ha'|ha'
  · have e : f.ge a = ⊥ := bot_unique ((f.ge_le_gt ha').trans_eq (Score.gt_ramp_one _))
    rw [e]
    exact ⟨s.R.d_bot _, _, isCompl_bot_top⟩
  have m := h.meter (hw.1.trans hw.2)
  have e : f.ge (1-(1-a)) = _ := (m.ramp q hw).ge ⟨sub_nonneg.mpr ha', sub_lt_self _ ha⟩
  rw [sub_sub_cancel] at e
  rw [e]
  exact ⟨h.zero_hand .., m.complement_one ..⟩
end Press.Law

namespace Source

/-- Candidate packet digit. -/
def tooth (A : Source s Ω D) (q w) :=
  (A.comp.S (whistle (s.hand D) q (max (min D w) 0))).gt 0

namespace Good

variable [PitchAPI] {l : Panel.Law Ω} {A : Source s Ω D} (h : A.Good l)
include h

lemma whistle_rec (q) {w} (hw : w ∈ Icc 0 D) :
    A.comp.Rec (whistle (s.hand D) q w) := by
  rcases hw.1.eq_or_lt with rfl|hw'
  · have e : (fun t => s.hand D q (t*0)) = fun _ => ⊥ :=
      funext fun _ => by rw [mul_zero]; exact (h.law.meter h.width.le).low q le_rfl
    rw [whistle,e,ramp_bot]
    exact A.comp.rec_constant 0
  obtain ⟨x,v,hx,_,he⟩ := (PitchAPI.pitch h.law).match_digit q w hw' hw.2
  let f := s.ink.cue D x
  let g := whistle (s.hand D) q w
  have hb : (f.scale w).InRange 0 w := by
    simpa [f,Fold.Ink.cue] using (Score.ramp_range (s.ink.stroke D x)).scale hw.1
  have hg : (g.scale w).InRange 0 w := by
    have : g.InRange 0 1 := Score.ramp_range _
    simpa using this.scale hw.1
  have hr := (A.resonance v).alias_rec hw.1
    (A.comp.rec_scale (h.calibrated hx) w) hb hg he
    (fun a => by rw [Score.ge_scale _ hw']; exact h.law.level q hw _)
  have hback := A.comp.rec_scale hr w⁻¹
  rw [Score.scale_scale _ hw.1 (by positivity),inv_mul_cancel₀ hw'.ne', Score.scale_one] at hback
  exact hback

lemma tag_tooth (q w) : A.comp.Tag (s.hand D q w) (A.tooth q w) := by
  have m := h.law.meter h.width.le
  have hw : max (min D w) 0 ∈ Icc 0 D := ⟨le_max_right .., max_le (min_le_left ..) h.width.le⟩
  refine ⟨_, h.whistle_rec q hw, ?_, rfl⟩
  have e := (m.ramp q hw).gt (t:=1) ⟨zero_le_one,le_rfl⟩
  rw [sub_self,one_mul,m.clip_span] at e
  exact e

lemma tag_pack (δ) : A.comp.Tag (pack (s.hand D) δ) (pack A.tooth δ) :=
  Compress.Tag.finite_sup _ (fun q => h.tag_tooth q (δ q))

lemma root_meter : Meter K.d D A.tooth where
  nonneg := h.width.le
  mass := A.comp.mass.trans (h.law.meter h.width.le).mass
  mono q := fun _ _ hw => ((h.tag_tooth ..).le (h.tag_tooth ..)).mpr
    ((h.law.meter h.width.le).mono q hw)
  len q w := (h.tag_tooth ..).rank.trans ((h.law.meter h.width.le).len q w)
  len_pack he := (h.tag_pack _).rank.trans ((h.law.meter h.width.le).len_pack he)

lemma signal_whistle (q) {w} (hw : w ∈ Icc 0 D) :
    A.comp.S (whistle (s.hand D) q w) = whistle A.tooth q w :=
  ExactCuts.eq {
    range := A.comp.inRange (Score.ramp_range _)
    gt ht := ((Compress.Tag.gt (h.whistle_rec q hw) _).eq (h.tag_tooth ..)).mpr
      (((h.law.meter h.width.le).ramp q hw).gt ht)
  }

lemma d_tooth (q w) : A.ar.d _ (A.tooth q w) = 0 := by
  rcases le_or_gt w 0 with hw|hw
  · rw [h.root_meter.low q hw,A.ar.d_bot]
  rcases le_or_gt D w with hw'|hw'
  · rw [h.root_meter.high q hw']
    exact (h.tower.flat 0).d_top _
  let f := whistle (s.hand D) q D
  have hd : D ∈ Icc 0 D := ⟨h.width.le, le_rfl⟩
  have he := A.comp.neutral (f := f) (Score.ramp_bounded _) (fun a => (h.law.level q hd a).1)
    (1-w/D)
  unfold f at he
  have ht : w/D ∈ Ico (0:ℝ) 1 := ⟨div_nonneg hw.le hd.1, (div_lt_one h.width).mpr hw'⟩
  rw [h.signal_whistle q hd, whistle,(h.root_meter.ramp q hd).ge ht,
    div_mul_cancel₀ _ h.width.ne'] at he
  exact he

lemma d_teeth (δ) : A.ar.d _ (pack A.tooth δ) = 0 :=
  degree_pack (h.tower.flat 0) h.d_tooth _

end Good
end Source

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
