module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Measurements

/-! # Flow of phase cost

Shifting a reading (§F3).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

variable {A : Arena}
variable {X S Q : Type}

private def frac (n : ℕ) : I :=
  ⟨1 / ((n:ℝ)+1), by positivity, by rw [div_le_one (by positivity)]; simp⟩

omit [Digit] in
private theorem frac_lim : Tendsto (fun n => (frac n:ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

section
variable [Alphabet X]

lemma lower_reread [ControlLaw] {l u : ℝ} (h : l ≤ u) (f : X → S) :
    Lower l (reread A l u f) := by
  unfold reread
  rw [show Lower l = Lower (A := A) (X := X) (0 + l) by simp]
  exact ControlLaw.Lower_shift (ControlLaw.lower_read A f (sub_nonneg.mpr h)) l

private theorem distant (l : ℝ) (a : A X) (f : X → S) (s : ℝ≥0) :
    Tendsto (fun n : ℕ => chord a (reread A l (l + (n+1:ℝ)*s) f) (frac n))
      atTop (𝓝 ((A.readRay f).flow s a)) := by

  let r := A.readRay f
  have tend : Tendsto (fun n => (frac n:ℝ) *
      (dist l 0 * √(width X) + dist (r 0) a)) atTop (𝓝 0) := by
    simpa using frac_lim.mul_const (dist l 0 * √(width X) + dist (r 0) a)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tend
  let t : ℝ≥0 := ⟨((n:ℝ)+1)*s, by positivity⟩
  have st : (s:ℝ) ≤ t := le_mul_of_one_le_left s.2 (by simp)
  have e : (s:ℝ) = frac n * (t:ℝ) := by
    change _ = (1 / ((n:ℝ)+1)) * (((n:ℝ)+1)*s)
    field_simp
  have ef : r.flow s a = chord a (r.flow t a) (frac n) := by
    apply eq_chord
    · rw [dist_comm _ a, r.dist_flow, r.dist_flow, e, mul_assoc]
    · rw [r.dist_flow_time, r.dist_flow, dist_comm, NNReal.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr st), e]
      exact le_of_eq (by ring)
  rw [show A.readRay f = r from rfl, ef, reread, add_sub_cancel_left]
  refine (dist_chord_tip ..).trans (mul_le_mul_of_nonneg_left ?_ (frac n).property.1)
  refine (dist_triangle _ (r t) _).trans (add_le_add ?_ ?_)
  · change dist (A.shift (r t) l) _ ≤ _
    simpa only [shift_zero] using (A.dist_shift_time (r t) l 0).le
  · simpa only [Ray.flow_ray, zero_add] using r.dist_flow_le t (r 0) a

theorem lower_flow [ControlLaw] {l : ℝ} {a : A X} (ha : Lower l a) (f : X → S) (s : ℝ≥0) :
    Lower l ((A.readRay f).flow s a) := by
  refine (ControlLaw.isClosed_lower l).mem_of_tendsto (distant l a f s) ?_
  exact Eventually.of_forall fun _ =>
    ha.chord (lower_reread (le_add_of_nonneg_right (by positivity)) f) _

end

namespace Meter.Laws
variable [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ} (h : Laws m k toll) [Alphabet Q]
include h

lemma fee_continuous (u : ℝ) (p : X → Q → ℂ) :
    Continuous (fun a => m.fee u a p) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) (fun a b => ?_)).continuous
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · norm_num
    linarith [h.lip u a b p]
  · norm_num
    rw [dist_comm]
    linarith [h.lip u b a p]

variable [Alphabet X]

private theorem along (u v : ℝ) (p : X → Q → ℂ) (f : X → S)
    {b : ℝ} (hb : ∀ t : ℝ, 0 ≤ t → m.fee (u+t*v) (reread A u (u+t) f) p ≤ b)
    (a : A X) (s : ℝ≥0) :
    m.fee (u+s*v) ((A.readRay f).flow s a) p ≤ m.fee u a p := by
  have tend : Tendsto (fun n => (1 - (frac n:ℝ)) * m.fee u a p + frac n * b)
      atTop (𝓝 (m.fee u a p)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub frac_lim |>.mul_const
      (m.fee u a p)).add (frac_lim.mul_const b)
  refine le_of_tendsto_of_tendsto'
    (((h.fee_continuous _ p).tendsto _).comp (distant u a f s)) tend ?_
  intro n
  simp only [Function.comp_apply]
  have e : u + s*v = (1 - (frac n:ℝ))*u + frac n * (u + ((n:ℝ)+1)*s*v) := by
    simp only [frac]
    field_simp
    ring
  rw [e]
  exact (h.chord_le ..).trans <|
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb _ (by positivity)) (frac n).property.1)

theorem fee_flow (u : ℝ) (a : A X) (p : X → Q → ℂ) (f : X → S) (s : ℝ≥0) :
    m.fee u ((A.readRay f).flow s a) p ≤ m.fee u a p := by
  simpa using h.along u 0 p f (b := gauge p) (fun t ht => by
    simpa using h.read_ghost u (le_add_of_nonneg_right ht : u ≤ _) f id p fun _ => Refines.id) a s

theorem fee_climb (u : ℝ) (a : A X) {p : X → Q → ℂ} {f : X → S} (hp : Refines f p) (s : ℝ≥0) :
    m.fee (u+s) ((A.readRay f).flow s a) p ≤ m.fee u a p := by
  simpa using h.along u 1 p f (b := gauge p) (fun t ht => by
    simpa using h.read_hot (le_add_of_nonneg_right ht : u ≤ _) f p hp) a s

/-- Shifting a reading (uniform quantitative bound). -/
theorem shift {l : ℝ} {a : A X} (ha : Lower l a)
    {d : ℝ} (hd : 0 ≤ d) {z : X → ℂ} {w : Q → ℂ} (sw : EvenList w)
    (hp : ∀ x q, ‖tone z w x q‖ ≤ d) {f : X → S} (hz : Refines f z) (s : ℝ≥0) :
    m.fee (l+s) ((A.readRay f).flow s a) (tone z w) ≤ 4 * d ∧
    m.fee (l+s) a (tone z w) ≤ 4 * d + 2 * s * √(shannon f) := by
  have ref : Refines f (tone z w) := fun _ _ e =>
    congrArg (fun v => fun q => v * w q) (hz e)
  have h₁ := (h.fee_climb _ _ ref s).trans (h.lower ha hd sw hp)
  refine ⟨h₁, (h.lip _ _ _ _).trans (add_le_add h₁ ?_)⟩
  rw [Ray.dist_flow, readRay_speed, mul_assoc]

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
