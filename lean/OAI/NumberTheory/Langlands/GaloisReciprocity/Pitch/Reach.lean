module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Forecast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Nests

import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Cylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ArcOps

/-!
# Reaching pitched apertures

Translate scalar overhead into exact aperture inclusions. Also box split
geometry for same-pitch comparisons.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections
open Filter

variable {K : Sky}

/-- Physical profile at a pitch of arc `a`. -/
def layer (K : Sky) (w : Window) (a : Arc) (i : ℤ) (x : ℝ) : Profile K.G :=
  (pitchedBox w.p a i x).profile

variable {w : Window} {a : Arc} {i j : ℤ} {x y : ℝ}

open Classical in
lemma layer_apply (hx : 0 < x) (z : K.Z) :
    layer K w a i x z = if z.1.toAdd ∈ (pitched w.p a i).region then x else 0 := by
  rw [layer,Box.profile_apply,pitchedBox]
  simp [hx]

lemma layer_region {z : K.Z} (h : layer K w a i x z ≠ 0) :
    z.1.toAdd ∈ (pitched w.p a i).region := by
  by_contra n
  apply h
  rw [layer,Box.profile_apply]
  exact ite_eq_right n

lemma layer_inBand (K : Sky) (w : Window) (a : Arc) (i : ℤ) (x : ℝ) :
    Seat.InBand K (layer K w a i x) (pitched w.p a i).lo (pitched w.p a i).hi :=
  Eventually.of_forall fun _ h => ⟨(layer_region h).1.le,(layer_region h).2⟩

lemma layer_twin (h : i ≠ j) :
    Seat.Twin K w.p (j-i) (layer K w a i x) (layer K w a j y) := by
  refine ⟨sub_ne_zero.mpr (Ne.symm h),_,_,
    (pitched w.p a i).short.trans_lt (bandwidth_lt _),layer_inBand ..,?_⟩
  have hb : (pitched w.p a j) = (pitched w.p a i).shift (↑(j-i) * logPrime w.p) := by
    ext <;> simp [pitched] <;> ring
  simpa [hb] using layer_inBand K w a j y

lemma Ahead.work (h : Ahead w a i j x y) {t u : ℝ}
    (ht : (pitched w.p a i).lo ≤ t) (hu : (pitched w.p a j).lo ≤ u) :
    w.len ≤ (y-x) * (logPrime w.p * Real.exp (min t u)) := by
  have hp := logPrime_pos w.p
  have help (k : ℤ) (z : ℝ) (hz : (pitched w.p a k).lo ≤ z)
      (hcost : overhead w.p w.len a k ≤ y-x) :
      w.len ≤ (y-x) * (logPrime w.p * Real.exp z) := by
    apply le_trans ((div_le_iff₀ (mul_pos hp (pitched w.p a k).lower_pos)).mp hcost)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hp.le)
      (sub_nonneg.mpr h.le)
  have hg := le_sub_iff_add_le'.mpr h.gap
  rcases le_total t u with he|he
  · rw [min_eq_left he]
    exact help i t ht ((le_max_left ..).trans hg)
  · rw [min_eq_right he]
    exact help j u hu ((le_max_right ..).trans hg)

variable {R : Arith} {S : Seat R K}

lemma Ahead.cross (h : Ahead w a i j x y) (e : S.P.Eval w.p) :
    S.Cross w.p (j-i) e (layer K w a i x) (layer K w a j y) w.len := by
  refine Eventually.of_forall fun z hx => ?_
  have hz := layer_region hx
  have hu : (S.hop w.p (j-i) e z).1.toAdd ∈ (pitched w.p a j).region := by
    rw [Seat.hop_time]
    simp [FBand.region,pitched] at *
    constructor <;> linarith
  rw [layer_apply (h.pos.trans_le h.le),layer_apply h.pos,ite_eq_left hz,ite_eq_left hu,Seat.rate]
  exact h.work hz.1.le (by simpa using hu.1.le)

lemma Ahead.nests (h : Ahead w a i j x y) (s : S.Laws) (C : R.Bundle)
    (hp : w.p ∈ S.m.retained) :
    S.Nests C w.p (-w.b) (-w.a) (layer K w a i x) (layer K w a j y) := by
  by_cases e : i = j
  · subst j
    apply s.nests_mono C hp
    refine Eventually.of_forall fun z => ?_
    rw [layer_apply (h.pos.trans_le h.le),layer_apply h.pos]
    split
    · exact h.le
    · exact le_rfl
  apply s.nests_cross C hp (layer_twin e)
  intro ev
  rw [show -w.a - -w.b = w.len by unfold Window.len; ring]
  exact h.cross ev

lemma layer_double (hx : 0 < x) :
    layer K w a i x + layer K w a i x = layer K w a i (2*x) := by
  apply Profile.ext
  intro z
  rw [Profile.add_apply,layer_apply hx,layer_apply (by positivity : 0 < 2*x)]
  split <;> ring

lemma layer_mass (hx : 0 < x) : (layer K w a i x).mass = x * a.len := by
  simp [layer,Box.mass_profile,Box.mass,pitchedBox,hx,pitched]

lemma layer_le {b : Arc} (hx : 0 < x) (h : b ≤ a) (z : K.Z) :
    layer K w b i x z ≤ layer K w a i x z := by
  rw [layer_apply hx,layer_apply hx]
  split
  · rename_i hz
    have hb : pitched w.p b i ≤ pitched w.p a i :=
      (FBand.shift_le_shift_iff ..).mpr h
    rw [ite_eq_left (show z.1.toAdd ∈ (pitched w.p a i).region from
      ⟨hb.1.trans_lt hz.1,hz.2.trans hb.2⟩)]
  · split <;> positivity

namespace SplitArc

variable {b c : Arc} (h : SplitArc a b c)
include h

lemma smaller_left : b ≤ a := ⟨h.left.le,by rw [h.seam,h.right]; exact c.lt.le⟩
lemma smaller_right : c ≤ a := ⟨by rw [h.left,←h.seam]; exact b.lt.le,h.right.ge⟩

lemma add_len : a.len = b.len + c.len := by
  simp [FBand.len,h.left,h.right,h.seam]

lemma disjoint_layer {z u : K.Z}
    (t : u.1.toAdd = z.1.toAdd + j * logPrime w.p) :
    layer K w b i x z = 0 ∨ layer K w c i x u = 0 := by
  by_contra! hf
  have hz := layer_region hf.1
  have hu := layer_region hf.2
  simp [pitched,FBand.region,t] at hz hu
  have hp := logPrime_pos w.p
  rcases le_or_gt j 0 with hn|hn
  · have hneg := mul_nonpos_of_nonpos_of_nonneg (show (j:ℝ) ≤ 0 by exact_mod_cast hn) hp.le
    linarith [h.seam]
  · have hpos := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ j by
      exact_mod_cast (show 1 ≤ j by omega)) hp.le
    linarith [h.left,h.right,a.short,bandwidth_lt w.p]

lemma aper_disjoint (s : S.Laws) (C : R.Bundle) (hp : w.p ∈ S.m.retained) :
    ∀ᶠ v in atTop,
      S.aper C v w.p (-w.b) (-w.a) (layer K w b i x) ⊓
      S.aper C v w.p (-w.b) (-w.a) (layer K w c i x) = ⊥ := by
  filter_upwards [eventually_ge_atTop
    ((layer K w b i x).mass+(layer K w c i x).mass)] with v hv
  apply bot_unique
  apply (S.P.place w.p).le_of_ele
  intro e
  unfold Arith.Place.Eval.ele
  rw [inf_bot_eq,Arith.Place.Eval.elength_bot]
  have hc (j : ℤ) : S.contact w.p j e (layer K w b i x) (layer K w c i x) = 0 :=
    S.contact_zero _ _ _ (Eventually.of_forall fun _ =>
      h.disjoint_layer (S.hop_time ..))
  refine (s.upper C hp (Eventually.of_forall fun _ =>
    h.disjoint_layer (j := 0) (by simp)) hv _ _ e).trans ?_
  simp [hc]

end SplitArc

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
