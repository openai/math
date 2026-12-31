module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Panels
public import OAI.NumberTheory.Langlands.BT.AptAPI

/-!
# Spring: midpoint characterization of exact collision

Take two marked families ("wings"), at capacity in the chamber.
Assume a matched critical bend, `z`. On each wing, increasing price
by a constant M gives a further bent lamp. We show:

The expected upper bound on overlap of complementary prefixes
holds through all depths **iff** the further bent lamps across
both wings always have midpoint `z + M/2`.

This is formulated just in the solar BT lattice, with a few
geometric properties of bends spelled out below. In particular
all areas are measured relative to the origin.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber

open Real Set

open Filter
open scoped Topology

structure Wing (X : Type) where
  lamp : ℝ → X
  rect : ℝ → ℝ → X

namespace Wing

variable {X : Type} [Lattice X] [Ranked X] [BT X]

structure Ready (A : Wing X) (o z : X) (κ : ℝ) : Prop where
  floor : o ≤ z
  base : A.lamp 0 = z
  size {M} : 0 ≤ M → area o (A.lamp M) = (κ + M * BT.mass X) / 2
  inter {t} (ht : t ∈ Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ H in atTop, area o (shift z C ⊓ A.rect t H) =
      (t - t^2/2) * κ + C * (t * BT.mass X)
  zero (H) : A.rect 0 H = o
  cap (t) {H} : 0 ≤ H → A.rect t H ≤ shift o H
  mono {t u} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hle : t ≤ u) {H K} : H ≤ K → A.rect t H ≤ A.rect u K
  slide {M} (hM : 0 ≤ M) {t} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ H in atTop, shift (A.lamp M) (-(M * (1-t))) ≤ z ⊔ A.rect t H
  catchUp {t u} (h : t < u) (hu : u ∈ Icc (0 : ℝ) 1) (C : ℝ) :
    ∀ᶠ M in atTop, ∀ᶠ H in atTop,
      shift (A.lamp M) (C - M * (1-t)) ≤ A.rect u H

def Overlap (A B : Wing X) (o : X) (κ : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ C : ℝ, 0 ≤ C →
    area o (A.rect t C ⊓ B.rect (1-t) C) ≤ t * (1-t) * κ

namespace Ready

variable {o z : X} {κ : ℝ} {A B : Wing X} (ha : A.Ready o z κ) (hb : B.Ready o z κ)
variable {t M : ℝ}

private lemma co (ht : t ∈ Icc (0 : ℝ) 1) : (1-t) ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

include ha

private lemma base_area : area o z = κ / 2 := by
  simpa [ha.base] using ha.size le_rfl

private lemma slide_zero (hM : 0 ≤ M) : shift (A.lamp M) (-M) ≤ z := by
  obtain ⟨H, h⟩ := (ha.slide hM (t := 0) ⟨le_rfl, zero_le_one⟩).exists
  simpa [ha.zero, sup_eq_left.mpr ha.floor] using h

include hb

private lemma distinct (h : A.Overlap B o κ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ H in atTop, (z ⊔ A.rect t H) ⊓ (z ⊔ B.rect (1-t) H) = z := by
  filter_upwards [ha.inter ht le_rfl, hb.inter (co ht) le_rfl,
    eventually_ge_atTop 0] with H h₁ h₂ hH
  rw [shift_zero] at h₁ h₂
  let x := A.rect t H
  let y := B.rect (1-t) H
  refine (eq_of_le_of_rk_ge (le_inf le_sup_left le_sup_left) ?_).symm
  suffices area o ((z ⊔ x) ⊓ (z ⊔ y)) ≤ area o z by simpa [x,y,area] using this
  have k := h t ht H hH
  have w : area o (x ⊔ y) ≤ area o ((z ⊔ x) ⊔ (z ⊔ y)) :=
    area_mono o (sup_le_sup le_sup_right le_sup_right)
  linarith only [k, h₁, h₂, w, base_area ha, area_mod o z x, area_mod o z y,
    area_mod o x y, area_mod o (z ⊔ x) (z ⊔ y)]

private lemma slippage (h : A.Overlap B o κ) (hM : 0 ≤ M) (t : ℝ) :
    shift (A.lamp M) (-(M * (1-t))) ⊓ shift (B.lamp M) (-(M * t)) ≤ z := by
  rcases le_total t 0 with k|k
  · have he : M ≤ M * (1-t) := le_mul_of_one_le_right hM (by linarith only [k])
    exact inf_le_left.trans ((shift_mono le_rfl (neg_le_neg he)).trans (slide_zero ha hM))
  rcases le_total 1 t with l|l
  · have he : M ≤ M * t := le_mul_of_one_le_right hM l
    exact inf_le_right.trans ((shift_mono le_rfl (neg_le_neg he)).trans (slide_zero hb hM))
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨k,l⟩
  obtain ⟨H, he, h₁, h₂⟩ := ((distinct ha hb h ht).and
    ((ha.slide hM ht).and (hb.slide hM (co ht)))).exists
  rw [sub_sub_cancel] at h₂
  exact (inf_le_inf h₁ h₂).trans_eq he

end Ready

variable [MetricSpace X] [BTMetric X] [BT.Flat X]

def Springs (A B : Wing X) (z : X) : Prop :=
  ∀ M : ℝ, 0 < M → interp (A.lamp M) (B.lamp M) (1/2) = shift z (M/2)

private lemma spans {x y z a b : X} (e : interp x y (1/2) = z) (hx : x ≤ a) (hy : y ≤ b) :
    z ≤ (z ⊓ a) ⊔ (z ⊓ b) := by
  have k := BT.isLUB_interp x y (t := 1/2) (by norm_num) (by norm_num)
  rw [e] at k
  apply k.2
  rintro _ ⟨s,rfl⟩
  have hz := k.1 (mem_range_self s)
  rcases le_total s 0 with hs|hs
  · exact le_sup_of_le_left (le_inf hz
      (inf_le_left.trans ((shift_le _ (by linarith only [hs])).trans hx)))
  · exact le_sup_of_le_right (le_inf hz
      (inf_le_right.trans ((shift_le _ (by linarith only [hs])).trans hy)))

namespace Ready

variable {o z : X} {κ : ℝ} {A B : Wing X} (ha : A.Ready o z κ) (hb : B.Ready o z κ)
include ha hb

lemma springs (h : A.Overlap B o κ) : A.Springs B z := by
  intro M hM
  apply eq_of_le_of_rk_ge
  · apply (BT.isLUB_interp _ _ (by norm_num) (by norm_num)).2
    rintro _ ⟨s,rfl⟩
    let t := (M/2 + s/2) / M
    have he : M * t = M/2 + s/2 := mul_div_cancel₀ _ hM.ne'
    dsimp only
    rw [le_shift_iff, shift_inf, shift_shift, shift_shift,
      show 1/2*s + -(M/2) = -(M * (1-t)) by rw [mul_sub, he]; ring,
      show 1/2*s-s + -(M/2) = -(M * t) by rw [he]; ring]
    exact slippage ha hb h hM.le t
  · rw [rk_shift, BT.rk_interp _ _ (by norm_num) (by norm_num)]
    have ea := ha.size hM.le
    have eb := hb.size hM.le
    have ez := base_area ha
    unfold area at ea eb ez
    linarith only [ea,eb,ez]

variable {t C : ℝ}

private lemma spanned (h : A.Springs B z) {u v} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hl : t < u) (hr : 1-t < v) (C : ℝ) :
    ∀ᶠ H in atTop,
      shift z C ≤ (shift z C ⊓ A.rect u H) ⊔ (shift z C ⊓ B.rect v H) := by
  obtain ⟨M,hM,h₁,h₂⟩ := ((eventually_gt_atTop 0).and
    ((ha.catchUp hl hu C).and (hb.catchUp hr hv C))).exists
  filter_upwards [h₁,h₂] with H hx hy
  refine spans ?_ hx hy
  rw [BT.interp_shift_shift _ _ (by norm_num) (by norm_num), h M hM, shift_shift]
  congr 1
  ring

private lemma bound (h : A.Springs B z) (ht : t ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    {u v} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hl : t < u) (hr : 1-t < v) :
    area o (A.rect t C ⊓ B.rect (1-t) C) ≤
      (u - u^2/2 + (v - v^2/2) - 1/2) * κ + C * ((u + v - 1) * BT.mass X) := by
  obtain ⟨H,span,h₁,h₂,hH⟩ := ((spanned ha hb h hu hv hl hr C).and
    ((ha.inter hu hC).and ((hb.inter hv hC).and (eventually_ge_atTop C)))).exists
  have kl := le_inf ((ha.cap t hC).trans (shift_mono ha.floor le_rfl)) (ha.mono ht hu hl.le hH)
  have kr := le_inf ((hb.cap (1-t) hC).trans (shift_mono hb.floor le_rfl))
    (hb.mono (co ht) hv hr.le hH)
  refine (area_mono o (inf_le_inf kl kr)).trans ?_
  have e : area o (shift z C) = κ / 2 + C * BT.mass X := by
    rw [← base_area ha, area, rk_shift, area]
    ring
  linarith only [h₁,h₂,e, area_mono o span,
    area_mod o (shift z C ⊓ A.rect u H) (shift z C ⊓ B.rect v H)]

lemma overlap (h : A.Springs B z) : A.Overlap B o κ := by
  intro t ht C hC
  rcases ht.1.eq_or_lt with k|k
  · rw [← k, ha.zero, zero_mul, zero_mul, area]
    exact sub_nonpos.mpr (rk_mono inf_le_left)
  rcases ht.2.eq_or_lt with l|l
  · rw [l, sub_self, hb.zero, mul_zero, zero_mul, area]
    exact sub_nonpos.mpr (rk_mono inf_le_right)
  let f := fun ε => (t+ε - (t+ε)^2/2 + (1-t+ε - (1-t+ε)^2/2) - 1/2) * κ +
    C * ((t+ε + (1-t+ε) - 1) * BT.mass X)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (t * (1-t) * κ)) := by
    rw [← show f 0 = t * (1-t) * κ by dsimp [f]; ring]
    apply ContinuousWithinAt.tendsto
    fun_prop
  apply ge_of_tendsto hf
  filter_upwards [Ioo_mem_nhdsGT k, Ioo_mem_nhdsGT (sub_pos.mpr l)] with ε he hd
  rcases he with ⟨hε,hle⟩
  have hle' := hd.2
  exact bound ha hb h ht hC ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith) (by linarith)

end Ready
end Wing

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber
