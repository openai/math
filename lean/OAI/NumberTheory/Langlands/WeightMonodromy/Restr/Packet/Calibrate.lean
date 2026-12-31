module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Source
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Admit
public import OAI.NumberTheory.Langlands.Compress.Tag
import OAI.NumberTheory.Langlands.RampLevels
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Enlarge
import OAI.NumberTheory.Langlands.WeightMonodromy.Digits

/-!
# Generic calibration

All admitted profile cues are recognized; the strict levels on both
sides are exactly the marks (even when a profile doesn't fit anywhere).
For the entropy marks we can pass from large width where this is
automatic; then use the comparison of tagged cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Set

section
variable {L : Type*} [CompleteLattice L]

/-- A score presenting a ramp path with exact cuts. -/
structure ExactCuts (p : ℝ → L) (f : Score L) : Prop where
  range : f.InRange 0 1
  gt {t : ℝ} : t ∈ Icc (0:ℝ) 1 → f.gt (1-t) = p t

variable {p : ℝ → L} {f : Score L}

lemma ExactCuts.eq (h : ExactCuts p f) : f = Score.ramp p := by
  apply Score.ext_gt
  intro x
  rw [Score.gt_ramp]
  split
  · next hx =>
      exact top_unique (by simpa [hx] using Score.le_iff_gt.mp h.range.1 x)
  · next hx =>
      apply le_antisymm
      · rw [Score.gt_eq]
        refine iSup₂_le fun s hs => ?_
        rcases le_total 1 s with h₁|h₁
        · exact le_trans (f.gt_antitone h₁) (by rw [(Score.gt_eq_bot ..).mpr h.range.2]; exact bot_le)
        · have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h₁, by linarith⟩
          refine le_iSup₂_of_le (1-s) ⟨ht.1, sub_lt_sub_left hs _⟩ ?_
          rw [← h.gt ht, sub_sub_cancel]
      · refine iSup₂_le fun t ht => ?_
        rw [← h.gt ⟨ht.1, by linarith [ht.2]⟩]
        exact f.gt_antitone (by linarith [ht.2])

lemma ExactCuts.ramp [Ranked L] [CutOK L] {m : ℝ} (h : IsRamp p m) :
    ExactCuts p (Score.ramp p) :=
  ⟨Score.ramp_range p, h.gt⟩

lemma ramp_bot : Score.ramp (fun _ => (⊥ : L)) = 0 := by
  apply Score.ext_gt
  simp [Score.gt_ramp, Score.zero_def]

end

section
variable {G : Ac} [Abel G] [Measured G] [LengthComplete G] {x y : G}

/-- Image relation on scores under an epimorphism. -/
def Images (p : Mor x y) (f : Score (Sb x)) (g : Score (Sb y)) : Prop :=
  ∀ t, p.push (f.gt t) = g.gt t

variable {p : Mor x y} {f : Score (Sb x)} {g : Score (Sb y)}
  {a : ℝ → Sb x} {b : ℝ → Sb y}

lemma Images.ge_le (h : Images p f g) (t : ℝ) : p.push (f.ge t) ≤ g.ge t := by
  rw [g.ge_eq_iInf_gt]
  exact le_iInf₂ fun _ hs => (p.push_mono (f.ge_le_gt hs)).trans_eq (h _)

lemma Images.ramp (he : p.Epic) (hab : ∀ t, p.push (a t) = b t) :
    Images p (Score.ramp a) (Score.ramp b) := by
  intro u
  rw [Score.gt_ramp,Score.gt_ramp]
  split
  · simpa using he.range
  · simp only [p.gc.l_iSup, hab]

lemma Images.zero (he : p.Epic) : Images p 0 0 := by
  intro t
  simp only [Score.zero_def, Score.gt_constant]
  split <;> simp [he.range]

lemma Images.scale (h : Images p f g) (he : p.Epic) (T : ℝ) :
    Images p (f.scale T) (g.scale T) := by
  rcases le_or_gt T 0 with ht|ht
  · rw [f.scale_neg_or_zero ht, g.scale_neg_or_zero ht]
    exact .zero he
  · intro t
    rw [f.gt_scale ht, g.gt_scale ht, h]

end

lemma profile_sup_scale {G : Type} (x y : StepProfile G) (t : ℝ) :
    (x ⊔ y).scale t = x.scale t ⊔ y.scale t := by
  ext
  simp [mul_max_of_nonneg _ _ (le_max_right t 0)]

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {x : StepProfile K.G}

namespace Press.Law

open Fold

variable (hs : s.Law)
include hs

lemma cue_base (D : ℝ) : s.ink.cue D 0 = 0 := by
  have e : s.ink.stroke D 0 = fun _ => ⊥ := funext fun t => by
    simp [Ink.stroke, hs.paint.zero]
  rw [Ink.cue, e, ramp_bot]

lemma cue_join (D : ℝ) (x y : StepProfile K.G) :
    s.ink.cue D (x ⊔ y) = s.ink.cue D x ⊔ s.ink.cue D y := by
  have e : s.ink.stroke D (x ⊔ y) = s.ink.stroke D x ⊔ s.ink.stroke D y := funext fun t => by
    simp [Ink.stroke,profile_sup_scale,hs.paint.join]
  rw [Ink.cue, e, Score.ramp_sup]
  rfl

lemma cue_projects {D' δ} (h : Desk.Cut D D' δ) (x : StepProfile K.G) :
    Images (s.R.gen.map (s.desk.proj K r.anchor D D' δ))
      (s.ink.cue D x) (s.ink.cue D' x) :=
  .ramp ((hs.desk.digits ..).proj_epic h) (fun _ => hs.paint.project h _)

lemma cue_cuts [PitchAPI] (hD : 0 ≤ D) (x : StepProfile K.G) :
    ExactCuts (s.ink.stroke D x) (s.ink.cue D x) where
  range := Score.ramp_range _
  gt ht := by
    let W := max D ((r.phase s.star).cost x)
    have h : Desk.Cut W D 0 := .zero hD (le_max_left ..)
    have hr : ExactCuts (s.ink.stroke W x) (s.ink.cue W x) :=
      .ramp ((PitchAPI.pitch hs).ramp s.star (le_max_right ..))
    rw [← hs.cue_projects h x _, hr.gt ht]
    exact hs.paint.project h _

lemma gt_cue_zero [PitchAPI] (hD : 0 ≤ D) (x : StepProfile K.G) :
    (s.ink.cue D x).gt 0 = s.ink.mark D x := by
  simpa [Ink.stroke] using (hs.cue_cuts hD x).gt (t := 1) ⟨zero_le_one,le_rfl⟩

end Press.Law

namespace Source.Good

variable {A : Source s Ω D} {l : Panel.Law Ω} (h : A.Good l)
include h

lemma calibrated : Admit r D x → A.comp.Rec (s.ink.cue D x) := by
  refine StepProfile.short_induction
    (P := fun x => Admit r D x → A.comp.Rec (s.ink.cue D x)) x
    (ε := 1/10) (by norm_num) ?_ ?_ ?_
  · intro _
    rw [h.law.cue_base]
    exact A.comp.rec_constant 0
  · intro _ _ _ hu hv ha
    rw [h.law.cue_join]
    exact A.comp.rec_sup (hu (ha.mono le_sup_left)) (hv (ha.mono le_sup_right))
  · intro g a b w hab hl hw ha
    have hz : w * logPrime r.anchor ≤ D := by
      simpa [Band.profile_apply, hab, max_eq_left hw.le] using ha a g
    simpa [Fold.atom] using h.recognize ⟨sub_pos.mpr hab, hl⟩ hw hz g a

variable [PitchAPI]

lemma tagged (hx : Admit r D x) : A.comp.Tag (s.ink.mark D x) (A.pad x) :=
  ⟨_, h.calibrated hx, h.law.gt_cue_zero h.width.le x, rfl⟩

lemma cuts (hx : Admit r D x) :
    ExactCuts (fun t => A.pad (x.scale t)) (A.comp.S (s.ink.cue D x)) where
  range := A.comp.inRange (Score.ramp_range _)
  gt ht := ((Compress.Tag.gt (h.calibrated hx) _).eq (h.tagged (hx.scale ht.2))).mpr
    ((h.law.cue_cuts h.width.le x).gt ht)

lemma pad_join (hx : Admit r D x) {y} (hy : Admit r D y) :
    A.pad (x ⊔ y) = A.pad x ⊔ A.pad y :=
  ((h.tagged (hx.sup hy)).eq ((h.tagged hx).sup (h.tagged hy))).mpr (h.law.paint.join ..)

lemma pad_base : A.pad 0 = ⊥ :=
  ((h.tagged (.zero r h.width.le)).eq (.bot _)).mpr (h.law.paint.zero D)

end Source.Good

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
