module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Imprint.Good.Bend
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Wing.Spring
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.Patch
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Wings and skins

Here we apply bend calculations to the wing and skin formalism.
Increasing the price and then sliding gives a natural upper bound
in terms of the original bend together with a prefix.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber

open Real Set

open Filter

variable {G L X : Type} [Lattice X] [Ranked X] [BT X] {o : X}
variable [CompleteLattice L] [Ranked L]

private lemma raised (R : Prism L o) {z : X} (hz : o ≤ z)
    {H C : ℝ} (hC : 0 ≤ C) (hH : C ≤ H) (e : L) :
    area o (shift z C ⊓ R.strip 0 H e) =
      area o (z ⊓ R.strip 0 (H-C) e) + C * rk e := by
  have hr : shift (z ⊔ R.strip 0 (H-C) e) C = shift z C ⊔ R.strip 0 H e := by
    rw [shift_sup, R.shift_strip, zero_add, sub_add_cancel, ← R.sup_strip_left hC, ← sup_assoc]
    exact sup_eq_left.mpr (le_sup_of_le_left (shift_mono hz le_rfl))
  have h₁ := rk_sup_add_rk_inf (shift z C) (R.strip 0 H e)
  have h₂ := rk_sup_add_rk_inf z (R.strip 0 (H-C) e)
  rw [← hr, rk_shift, rk_shift, R.rk_strip (hC.trans hH)] at h₁
  rw [R.rk_strip (sub_nonneg.mpr hH)] at h₂
  unfold area
  linarith only [h₁,h₂]

namespace Imprint

variable (R : Imprint G L o)

def wing (x : StepProfile G) (p : ℝ) : Wing X where
  lamp := R.bend x p
  rect t := R.rect (x.scale t)

def skin : Skin G X where
  cap := shift o
  rect := R.rect
  bend x p := R.bend x p 0

lemma skin_area (w) : R.skin.area w = area o w := by
  simp [Skin.area, skin, area]

lemma cap (x) {H} (hH : 0 ≤ H) : R.rect x H ≤ shift o H :=
  R.prism.strip_le hH _

lemma tall (x) {T H} (hh : T ≤ H) : R.rect x T ≤ R.rect x H :=
  R.prism.strip_mono_right _ hh _

private lemma shifted (x) {T d} (hd : d ≤ 0) {H} (hH : T + d ≤ H) :
    shift (R.rect x T) d ≤ R.rect x H := by
  rw [rect, R.prism.shift_strip, zero_add]
  exact (R.prism.strip_mono_left hd _ _).trans (R.tall _ hH)

namespace Good

variable [CutOK L] [RankCC X] {R}
variable {P : PhaseData G} {B : ℝ} {x y : StepProfile G} {a b t H p M : ℝ}
variable (h : R.Good P B)
include h

/-- Staircase upper bound. -/
lemma stair (hp : 0 ≤ p) (hM : 0 ≤ M) (hx : Fits P B x)
    (hs : x.support ≤ Band.Ico a b) (ht : t ∈ Icc (0 : ℝ) 1)
    (hH : rate p M b ≤ H) :
    R.bend x p M ≤ R.rect (x.scale t) H ⊔ shift o (rate p M b * (1-t)) := by
  have k := rate_nonneg hp hM b
  refine (h.bend_upper hp hM hx hs).trans (R.prism.needle_min (h.ramp hx) k ?_)
  intro u hu
  rcases le_total u t with l|l
  · exact le_sup_of_le_left ((R.tall (x.scale u)
      ((mul_le_of_le_one_right k (sub_le_self 1 hu.1)).trans hH)).trans
      (h.rect_le (hx.mono (scale_le _ ht.2)) (StepProfile.scale_mono le_rfl l) H))
  · exact le_sup_of_le_right ((R.cap (x.scale u) (mul_nonneg k (sub_nonneg.mpr hu.2))).trans
      (shift_mono le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left l _) k)))

private lemma catches (hp : 0 ≤ p) (hx : Fits P B x)
    {u} (hlt : t < u) (hu : u ∈ Icc (0 : ℝ) 1) (C : ℝ) :
    ∀ᶠ M in atTop, ∀ᶠ H in atTop,
      shift (R.bend x p M) (C-M*(1-t)) ≤ R.rect (x.scale u) H := by
  obtain ⟨a,hs⟩ := hx.interval
  let b := a + P.L
  filter_upwards [eventually_ge_atTop 0,
    eventually_ge_atTop ((C+p*exp b*(1-u))/(u-t))] with M hM hlarge
  have k : C-M*(1-t) ≤ -(rate p M b * (1-u)) := by
    unfold rate
    linarith only [(div_le_iff₀ (sub_pos.mpr hlt)).mp hlarge]
  have he := mul_nonneg (rate_nonneg hp hM b) (sub_nonneg.mpr hu.2)
  filter_upwards [eventually_ge_atTop (rate p M b)] with H hH
  refine (shift_mono (h.stair hp hM hx hs hu hH) k).trans ?_
  rw [shift_sup, shift_shift, add_neg_cancel, shift_zero]
  exact sup_le (shift_le _ (neg_nonpos.mpr he)) (R.floor ..)

variable [Finite G]

private lemma slides (hp : 0 ≤ p) (hx : Fits P B x)
    (hM : 0 ≤ M) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ H in atTop,
      shift (R.bend x p M) (-(M * (1-t))) ≤ R.bend x p 0 ⊔ R.rect (x.scale t) H := by
  obtain ⟨a,hs⟩ := hx.interval
  have hl : a ≤ a + P.L := le_add_of_nonneg_right (by linarith only [h.valid.L_bound])
  filter_upwards [eventually_ge_atTop (rate p M (a + P.L))] with H hH
  rw [shift_le_iff]
  apply h.bend_min hp hM hx hs hl
  intro s hs'
  have hr := h.ramp (hx.mono (tail_le x s))
  have k := rate_nonneg hp hM s
  apply R.prism.needle_min hr k
  intro u hu
  rw [← shift_le_iff]
  change shift (R.rect ((tail x s).scale u) _) _ ≤ _
  have hd := neg_nonpos.mpr (mul_nonneg hM (sub_nonneg.mpr ht.2))
  rcases le_total u t with hy|hy
  · have hsub := StepProfile.scale_mono (tail_le x s) hy
    have hv := (mul_le_of_le_one_right k (sub_le_self 1 hu.1)).trans
      ((rate_mono hp M hs'.2).trans hH)
    exact le_sup_of_le_right ((shift_le _ hd).trans ((R.tall _ hv).trans
      (h.rect_le (hx.mono (scale_le _ ht.2)) hsub _)))
  · have hm : rate p M s * (1-u) + -(M * (1-t)) ≤ rate p 0 s * (1-u) := by
      unfold rate
      linear_combination M * hy
    exact le_sup_of_le_left ((shifted R _ hd hm).trans
      ((R.prism.shade_le hr (rate_nonneg hp le_rfl s) hu).trans (h.bend_gen hp le_rfl hx s)))

lemma ready (hp : 0 ≤ p) (hx : Fits P B x) (hfull : x.mass = BT.mass X) :
    (R.wing x p).Ready o (R.bend x p 0) (p*x.cost) where
  floor := h.bend_floor hp le_rfl hx
  base := rfl
  size hM := by rw [← hfull]; exact h.area_bend hp hM hx
  zero H := by
    change R.prism.strip 0 H (R.stroke x 0) = _
    rw [(h.ramp hx).zero, Prism.strip_bot, shift_zero]
  cap _ _ hH := R.cap _ hH
  mono _ hu hle _ _ hHK := (R.tall _ hHK).trans
    (h.rect_le (hx.mono (scale_le _ hu.2)) (StepProfile.scale_mono le_rfl hle) _)
  slide hM _ ht := slides h hp hx hM ht
  catchUp ht hu C := catches h hp hx ht hu C
  inter {t} ht {C} hC := by
    obtain ⟨a,hs⟩ := hx.interval
    have hl : a ≤ a + P.L := le_add_of_nonneg_right (by linarith only [h.valid.L_bound])
    filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (rate p 0 (a+P.L) + C)]
      with H hH htop
    change area o (_ ⊓ R.prism.strip 0 H (R.stroke x t)) = _
    rw [raised R.prism (h.bend_floor hp le_rfl hx) hC hH, (h.ramp hx).rk_eq ht]
    change area o (_ ⊓ R.rect (x.scale t) (H - C)) + _ = _
    rw [h.inter_bend hp le_rfl hx hs hl ht (le_sub_iff_add_le.mpr htop), hfull]
    ring

lemma fan (hp : 0 ≤ p) (hx : Fits P B x) (hs : x.support ≤ Band.Ico a b)
    (hab : a ≤ b) : R.skin.Fan x p a b := by
  have e s : p * exp s = rate p 0 s := (add_zero _).symm
  exact {
    area := by rw [skin_area]; simpa [skin] using h.area_bend hp le_rfl hx
    inter := by
      intro T u hT hu
      rw [e] at hT
      rw [skin_area]
      simpa [skin] using h.inter_bend hp le_rfl hx hs hab hu hT
    inside := by
      intro T hT
      rw [e] at hT
      exact h.bend_inside hp le_rfl hx hs hT
    lower := by
      intro t ht
      rw [e, mul_comm (1-t)]
      exact (R.prism.shade_le (h.ramp hx) (rate_nonneg hp le_rfl a) ht).trans
        (h.bend_lower hp le_rfl hx hs)
    upper := by
      intro T t hT ht
      rw [e] at hT
      rw [e, mul_comm (1-t)]
      exact h.stair hp le_rfl hx hs ht hT
  }

lemma skin_good (overlap :
    ∀ {l j b c x y}, P.Cluster l j b c x y → b ≤ B →
    P.Exact j c x y → P.Full b x → P.Full b y →
    (R.wing x (b*c)).Overlap (R.wing y (b*c*exp (-(j * P.L)))) o (b*c*x.cost)) :
    R.skin.Good P B where
  clip _ _ _ _ hT hU := (R.prism.inf_strip_right hT hU _).symm
  mono _ hy _ hb he _ _ := h.rect_le (fits hy hb) he _
  apart := by
    intro l b x y _ _ hz hb ha T hT
    have hf := fits hz hb
    have hs : x ⊔ y ≤ x + y := sup_le le_self_add le_add_self
    change _ ≤ shift o 0
    rw [shift_zero]
    exact h.apart (hf.mono hs) ha hT
  fan hx hb _ hl _ hs _ hp := h.fan hp (fits hx hb) hs hl
  cluster hk hb := h.cluster hk hb
  full := by
    intro l j b c x y hk hb he fx fy t T ht hT
    rw [skin_area]
    have hn := mul_nonneg hk.left.nonneg hk.nonneg
    exact overlap hk hb he fx fy t ht T ((mul_nonneg hn (exp_pos _).le).trans hT)

end Good
end Imprint

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber
