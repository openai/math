module

public import OAI.NumberTheory.Langlands.BT.AptAPI
import Mathlib.Tactic.FieldSimp

/-!
# Reading a score-response from a BT direction segment

A pulse has score-response `f` applied to the speed. On a segment
of duration `t`, read in the two-point apartment. Shorter segments
work through the slope threshold.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open BT

def Speed (t : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, f x - f y ≤ t * max (x-y) 0

open Classical in
def response (t : ℝ) (f : ℝ → ℝ) : Ramp :=
  if h : 0 < t ∧ Speed t f then
    ⟨fun s => f (s/t), fun x y => (h.2 ..).trans (by
      rw [← sub_div, mul_max_of_nonneg _ _ h.1.le, mul_zero, mul_div_cancel₀ _ h.1.ne'])⟩
  else 0

def pulse {X : Type*} [Lattice X] [Ranked X] [BT X]
    (o z : X) (t : ℝ) (f : ℝ → ℝ) : X :=
  apt o z (response t f)

variable {t t' : ℝ} {f g : ℝ → ℝ}

lemma Speed.mono (h : Speed t f) (ht : t ≤ t') : Speed t' f :=
  fun _ _ => (h ..).trans (mul_le_mul_of_nonneg_right ht (le_max_right ..))

lemma Speed.response_apply (h : Speed t f) (ht : 0 < t) (x) :
    response t f x = f (x/t) := by rw [response,dite_eq_left ⟨ht,h⟩]; rfl

lemma Speed.response_mul (h : Speed t f) (ht : 0 < t) (x) :
    response t f (t*x) = f x := by
  rw [h.response_apply ht, mul_div_cancel_left₀ _ ht.ne']

variable {X : Type*} [Lattice X] [Ranked X] [BT X] (o z : X)

section

variable [Charted X]

lemma pulse_le_shift (ht : 0 < t) (hf : Speed t f) (hg : Speed t g)
    (a) (h : ∀ x, f x ≤ g x + a) :
    pulse o z t f ≤ shift (pulse o z t g) a := by
  rw [pulse,pulse,← apt_add]
  refine monotone_apt _ _ fun x => ?_
  rw [hf.response_apply ht, Ramp.add_apply, hg.response_apply ht]
  exact h _

lemma pulse_le_pulse (ht : 0 < t) (hf : Speed t f) (hg : Speed t g) (h : f ≤ g) :
    pulse o z t f ≤ pulse o z t g := by
  simpa only [shift_zero] using pulse_le_shift o z ht hf hg 0 (fun x => by simpa using h x)

lemma pulse_le_base (ht : 0 < t) (hf : Speed t f) (a) (h : ∀ x, f x ≤ a) :
    pulse o z t f ≤ shift o a := by
  rw [← apt_const o z a]
  refine monotone_apt _ _ fun x => ?_
  rw [hf.response_apply ht]
  exact h _

lemma pulse_le_iff (ht : 0 < t) (hf : Speed t f) (x : X) :
    pulse o z t f ≤ x ↔
      ∀ v, shift (o ⊓ shift z (-(t*v))) (f v) ≤ x := by
  simp only [shift_inf,shift_shift,neg_add_eq_sub]
  constructor
  · intro h v
    refine le_trans ?_ h
    rw [← hf.response_mul ht v]
    exact (isLUB_apt ..).1 (Set.mem_range_self _)
  · intro h
    refine (isLUB_apt ..).2 ?_
    rintro _ ⟨s,rfl⟩
    simpa [hf.response_apply ht,mul_div_cancel₀ _ ht.ne'] using h (s/t)

private lemma apt_apt (a b c : Ramp) (h : ∀ s, c s = b (a s)) :
    apt o (apt o z a) b = apt o z c := by
  apply le_antisymm
  · refine (isLUB_apt ..).2 ?_
    rintro _ ⟨s,rfl⟩
    dsimp only
    rw [← apt_const o z, ← apt_add, ← apt_inf]
    refine monotone_apt _ _ fun x => ?_
    rw [h,Ramp.inf_apply,Ramp.const_apply,Ramp.add_apply]
    rcases le_total s (a x) with hs|hs
    · exact (min_le_left ..).trans (b.monotone hs)
    · exact (min_le_right ..).trans (by linarith only [b.sub_le hs])
  · refine (isGLB_apt ..).2 ?_
    rintro _ ⟨s,rfl⟩
    dsimp only
    rw [← apt_const o z, ← apt_add, ← apt_sup]
    refine monotone_apt _ _ fun x => ?_
    rw [h,Ramp.sup_apply,Ramp.const_apply,Ramp.add_apply]
    rcases le_total s (a x) with hs|hs
    · exact le_trans (by linarith only [b.sub_le hs]) (le_max_right ..)
    · exact (b.monotone hs).trans (le_max_left ..)

end

lemma pulse_interp [Flat X] [MetricSpace X] [BTMetric X]
    (ht : 0 < t) (ht' : t ≤ t') (hf : Speed t f) :
    pulse o (interp o z (t/t')) t f = pulse o z t' f := by
  have h := ht.trans_le ht'
  rw [pulse,pulse,interp_eq_apt]
  refine apt_apt _ _ _ _ _ fun x => ?_
  rw [(hf.mono ht').response_apply h,hf.response_apply ht,
    Ramp.mix_apply _ _ (div_nonneg ht.le h.le) ((div_le_one h).mpr ht'),
    Ramp.zero_apply,mul_zero,zero_add,Ramp.id_apply]
  congr 1
  field_simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
