module

public import OAI.NumberTheory.Transcendence.Arith.Exponent.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponent API

Basic tools for proving and translating between exponent bounds.

`MinLower` and `MinUpper` are the two halves of `HasMinAsymptotic`;
lower bounds correspond to *upper* bounds on approximation exponents.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter

variable {α : Type*} {P : α → Prop} {height error : α → ℝ} {r : ℝ}

def FiniteLevels (P : α → Prop) (height : α → ℝ) : Prop :=
  ∀ H, {x | P x ∧ height x ≤ H}.Finite

/-- Lower bound on minimum. -/
def MinLower (P : α → Prop) (height error : α → ℝ) (r : ℝ) : Prop :=
  ∀ w : ℝ, r < w → ∀ᶠ H : ℝ in atTop,
    ∀ x, P x → height x ≤ H → H ^ (-w) ≤ error x

/-- Upper bound on minimum. -/
def MinUpper (P : α → Prop) (height error : α → ℝ) (r : ℝ) : Prop :=
  ∀ w : ℝ, w < r → ∀ᶠ H : ℝ in atTop,
    ∃ x, P x ∧ height x ≤ H ∧ error x ≤ H ^ (-w)

lemma HasMinAsymptotic.lower (h : HasMinAsymptotic P height error r) :
    MinLower P height error r := by
  intro w hw
  filter_upwards [h _ (sub_pos.mpr hw)] with H hH
  rw [show -w = -r - (w-r) by ring]
  exact hH.1

lemma HasMinAsymptotic.upper (h : HasMinAsymptotic P height error r) :
    MinUpper P height error r := by
  intro w hw
  filter_upwards [h _ (sub_pos.mpr hw)] with H hH
  rw [show -w = -r + (r-w) by ring]
  exact hH.2

lemma MinLower.asymptotic (lo : MinLower P height error r) (hi : MinUpper P height error r) :
    HasMinAsymptotic P height error r := by
  intro ε hε
  simpa only [neg_add', neg_sub', sub_eq_add_neg, neg_neg] using
    (lo (r+ε) (by linarith)).and (hi (r-ε) (by linarith))

lemma MinLower.error_pos (h : MinLower P height error r) {x : α} (hx : P x) : 0 < error x := by
  obtain ⟨w,hw⟩ := exists_gt r
  obtain ⟨H,hH,h0,hxH⟩ := ((h w hw).and ((eventually_gt_atTop 0).and
    (eventually_ge_atTop (height x)))).exists
  exact (Real.rpow_pos_of_pos h0 _).trans_le (hH x hx hxH)

/-! ## Constants -/

lemma eventually_mul_rpow_lt_mul_rpow {a b : ℝ} (h : a < b) (C : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ H : ℝ in atTop, C * H ^ a < D * H ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually
      (eventually_gt_atTop (C / D)), eventually_gt_atTop 0] with H hH h0
  rw [Real.rpow_sub h0, div_lt_div_iff₀ hD (Real.rpow_pos_of_pos h0 _)] at hH
  rwa [mul_comm D]

lemma eventually_mul_rpow_lt {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ H : ℝ in atTop, C * H ^ a < H ^ b := by
  simpa using eventually_mul_rpow_lt_mul_rpow h C one_pos

lemma eventually_lt_mul_rpow {a b D : ℝ} (h : a < b) (hD : 0 < D) :
    ∀ᶠ H : ℝ in atTop, H ^ a < D * H ^ b := by
  simpa using eventually_mul_rpow_lt_mul_rpow h 1 hD

lemma MinUpper.of_const (h : ∀ w : ℝ, w < r → ∃ C : ℝ, ∀ᶠ H : ℝ in atTop,
    ∃ x, P x ∧ height x ≤ H ∧ error x ≤ C * H ^ (-w)) : MinUpper P height error r := by
  intro w hw
  obtain ⟨v,hv,hvr⟩ := exists_between hw
  obtain ⟨C,hC⟩ := h v hvr
  filter_upwards [hC, eventually_mul_rpow_lt (neg_lt_neg hv) C] with H hH hC
  obtain ⟨x,hx,hH,hxC⟩ := hH
  exact ⟨x,hx,hH,hxC.trans hC.le⟩

lemma MinUpper.of_scaled (h : ∀ w : ℝ, w < r → ∃ A C : ℝ, 0 < A ∧ ∀ᶠ H : ℝ in atTop,
    ∃ x, P x ∧ height x ≤ A * H ∧ error x ≤ C * H ^ (-w)) : MinUpper P height error r := by
  apply of_const
  intro w hw
  obtain ⟨A,C,hA,hC⟩ := h w hw
  refine ⟨C * (A⁻¹)^(-w), ?_⟩
  have ht : Tendsto (fun H ↦ A⁻¹ * H) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (inv_pos.mpr hA)).mpr tendsto_id
  filter_upwards [ht.eventually hC, eventually_ge_atTop 0] with H hH h0
  rwa [mul_inv_cancel_left₀ hA.ne', Real.mul_rpow (inv_pos.mpr hA).le h0, ← mul_assoc] at hH

lemma MinLower.of_const (h : ∀ w : ℝ, r < w → ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop,
    ∀ x, P x → height x ≤ H → C * H ^ (-w) ≤ error x) : MinLower P height error r := by
  intro w hw
  obtain ⟨v,hrv,hv⟩ := exists_between hw
  obtain ⟨C,hC,h⟩ := h v hrv
  filter_upwards [h, eventually_lt_mul_rpow (neg_lt_neg hv) hC] with H hH hC x hx hxH
  exact hC.le.trans (hH x hx hxH)

lemma MinLower.lower_bound (h : MinLower P height error r)
    (hmin : ∀ x, P x → 1 ≤ height x) (w : ℝ) (hw : r < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, P x → C * height x ^ (-w) ≤ error x := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((h w hw).and (eventually_ge_atTop 1))
  have hp := (hA A le_rfl).2
  have hp' := zero_lt_one.trans_le hp
  refine ⟨A ^ (-w), Real.rpow_pos_of_pos hp' _, fun x hx ↦ ?_⟩
  have hx1 := hmin x hx
  have hx0 := zero_le_one.trans hx1
  rw [← Real.mul_rpow hp'.le hx0]
  exact (hA _ (le_mul_of_one_le_right hp'.le hx1)).1 x hx (le_mul_of_one_le_left hx0 hp)

lemma MinLower.of_lower_bound (hr : 0 ≤ r) (hp : ∀ x, P x → 0 < height x)
    (h : ∀ w : ℝ, r < w → ∃ C : ℝ, 0 < C ∧ ∀ x, P x → C * height x ^ (-w) ≤ error x) :
    MinLower P height error r := by
  apply of_const
  intro w hw
  obtain ⟨C,hC,h⟩ := h w hw
  refine ⟨C,hC,.of_forall fun H x hx hxH ↦ le_trans ?_ (h x hx)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (hp x hx) hxH (neg_nonpos.mpr (hr.trans hw.le))) hC.le

/-! ## Finite levels -/

lemma infinite_verify {p : α → Prop} (h : ∀ B : ℝ, ∃ x, p x ∧ B < height x) :
    {x | p x}.Infinite := by
  intro hf
  obtain ⟨B,hB⟩ := (hf.image height).bddAbove
  obtain ⟨x,hx,hxB⟩ := h B
  exact hxB.not_ge (hB ⟨x,hx,rfl⟩)

namespace FiniteLevels

lemma mono {Q : α → Prop} (h : FiniteLevels P height) (hq : ∀ x, Q x → P x) :
    FiniteLevels Q height :=
  fun H ↦ (h H).subset fun _ ⟨hx,hH⟩ ↦ ⟨hq _ hx,hH⟩

lemma of_image {β : Type*} {Q : β → Prop} {height' : β → ℝ} (h : FiniteLevels Q height')
    (f : β → α) (hf : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ height x ∧ f y = x) :
    FiniteLevels P height := by
  intro H
  refine ((h H).image f).subset ?_
  rintro x ⟨hx,hxH⟩
  obtain ⟨y,hy,hyx,rfl⟩ := hf x hx
  exact ⟨y,⟨hy,hyx.trans hxH⟩,rfl⟩

lemma exists_tall (h : FiniteLevels P height) {p : α → Prop}
    (hi : {x | P x ∧ p x}.Infinite) (B : ℝ) :
    ∃ x, P x ∧ p x ∧ B < height x := by
  obtain ⟨x,⟨hx,hp⟩,h'⟩ := hi.exists_notMem_finite (h B)
  exact ⟨x,hx,hp,lt_of_not_ge fun hxB ↦ h' ⟨hx,hxB⟩⟩

lemma positive_min (h : FiniteLevels P height) (hp : ∀ x, P x → 0 < error x) (B : ℝ) :
    ∃ c > (0 : ℝ), ∀ x, P x → height x ≤ B → c ≤ error x := by
  by_cases hn : {x | P x ∧ height x ≤ B}.Nonempty
  · obtain ⟨x,hx,hmin⟩ := Set.exists_min_image _ error (h B) hn
    exact ⟨_,hp _ hx.1,fun _ hy hyB ↦ hmin _ ⟨hy,hyB⟩⟩
  · exact ⟨1,one_pos,fun _ hx hxB ↦ (hn ⟨_,hx,hxB⟩).elim⟩

end FiniteLevels

/-! ## Uniform exponents -/

lemma le_uniformExponent (h : ∀ᶠ H : ℝ in atTop, ∃ x, P x ∧ height x ≤ H ∧ error x < H ^ (-r)) :
    (r : EReal) ≤ uniformExponent P height error :=
  le_iSup₂_of_le r h le_rfl

lemma uniformExponent_eq_weak :
    uniformExponent P height error = uniformExponentWeak P height error := by
  apply le_antisymm
  · refine iSup₂_le fun w h ↦ le_iSup₂_of_le w ?_ le_rfl
    filter_upwards [h] with H hH
    obtain ⟨x,hx,hxH,herr⟩ := hH
    exact ⟨x,hx,hxH,herr.le⟩
  · refine iSup₂_le fun w h ↦ le_of_not_gt fun hlt ↦ ?_
    obtain ⟨v,hv,hvw⟩ := EReal.exists_between_coe_real hlt
    apply hv.not_ge
    apply le_uniformExponent
    filter_upwards [h, eventually_gt_atTop 1] with H hH hp
    obtain ⟨x,hx,hxH,herr⟩ := hH
    exact ⟨x,hx,hxH,herr.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hp
      (neg_lt_neg (EReal.coe_lt_coe_iff.mp hvw)))⟩

lemma MinUpper.le_uniform (h : MinUpper P height error r) :
    (r : EReal) ≤ uniformExponent P height error := by
  rw [uniformExponent_eq_weak]
  by_contra! hlt
  obtain ⟨w,hw,hwr⟩ := EReal.exists_between_coe_real hlt
  exact hw.not_ge (le_iSup₂_of_le w (h w (EReal.coe_lt_coe_iff.mp hwr)) le_rfl)

lemma MinLower.uniform_le (h : MinLower P height error r) :
    uniformExponent P height error ≤ r := by
  refine iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hwr ↦ ?_)
  obtain ⟨H,hH,x,hx,hxH,herr⟩ := ((h w hwr).and hw).exists
  exact herr.not_ge (hH x hx hxH)

lemma HasMinAsymptotic.uniform (h : HasMinAsymptotic P height error r) :
    uniformExponent P height error = r :=
  h.lower.uniform_le.antisymm h.upper.le_uniform

/-! ## Ordinary exponents -/

lemma le_ordinaryExponent (h : {x | P x ∧ error x < height x ^ (-r)}.Infinite) :
    (r : EReal) ≤ ordinaryExponent P height error :=
  le_iSup₂_of_le r h le_rfl

/-- For proving a lower bound it's enough to produce solutions at arbitrarily
large heights, even with constant losses. -/
lemma le_ordinaryExponent_of_arbitrarily
    (h : ∃ C : ℝ, ∀ B : ℝ, ∃ x, P x ∧ B < height x ∧ error x ≤ C * height x ^ (-r)) :
    (r : EReal) ≤ ordinaryExponent P height error := by
  by_contra! hlt
  obtain ⟨C,h⟩ := h
  obtain ⟨w,hw,hwr⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (eventually_mul_rpow_lt (neg_lt_neg (EReal.coe_lt_coe_iff.mp hwr)) C)
  apply hw.not_ge
  apply le_ordinaryExponent
  apply infinite_verify (height := height)
  intro B
  obtain ⟨x,hx,hxB,herr⟩ := h (max A B)
  exact ⟨x, ⟨hx,herr.trans_lt (hA _ ((le_max_left ..).trans hxB.le))⟩,
    (le_max_right ..).trans_lt hxB⟩

lemma ordinaryExponent_eq_weak (hf : FiniteLevels P height) :
    ordinaryExponent P height error = ordinaryExponentWeak P height error := by
  apply le_antisymm
  · refine iSup₂_le fun w h ↦ le_iSup₂_of_le w ?_ le_rfl
    apply Set.Infinite.mono _ h
    rintro x ⟨hx,hx'⟩
    exact ⟨hx,hx'.le⟩
  · refine iSup₂_le fun w h ↦ le_ordinaryExponent_of_arbitrarily ⟨1, fun B ↦ ?_⟩
    obtain ⟨x,hx,herr,hxB⟩ := hf.exists_tall h B
    exact ⟨x,hx,hxB,by rwa [one_mul]⟩

lemma MinLower.ordinary_le (h : MinLower P height error r) (hf : FiniteLevels P height) :
    ordinaryExponent P height error ≤ r := by
  refine iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hwr ↦ ?_)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h w hwr)
  obtain ⟨x,hx,herr,hxA⟩ := hf.exists_tall hw A
  exact herr.not_ge (hA _ hxA.le x hx le_rfl)

lemma exists_of_lt_ordinaryExponent (h : (r : EReal) < ordinaryExponent P height error)
    (hf : FiniteLevels P height) (B : ℝ) :
    ∃ x, P x ∧ B < height x ∧ error x < height x ^ (-r) := by
  obtain ⟨w,hw⟩ := lt_iSup_iff.mp h
  obtain ⟨hi,hr⟩ := lt_iSup_iff.mp hw
  obtain ⟨x,hx,herr,hxB⟩ := hf.exists_tall hi (max B 1)
  rw [max_lt_iff] at hxB
  exact ⟨x,hx,hxB.1,herr.trans (Real.rpow_lt_rpow_of_exponent_lt hxB.2
    (neg_lt_neg (EReal.coe_lt_coe_iff.mp hr)))⟩

lemma uniform_le_ordinary (hf : FiniteLevels P height) (hp : ∀ x, P x → 0 < error x)
    (hw : 0 < uniformExponent P height error) :
    uniformExponent P height error ≤ ordinaryExponent P height error := by
  by_contra! hlt
  obtain ⟨v,hv⟩ := lt_iSup_iff.mp (max_lt hw hlt)
  obtain ⟨hi,hv'⟩ := lt_iSup_iff.mp hv
  rw [max_lt_iff, EReal.coe_pos] at hv'
  apply hv'.2.not_ge
  apply le_ordinaryExponent
  apply infinite_verify (height := height)
  intro B
  obtain ⟨c,hc,hmin⟩ := hf.positive_min hp (max 0 B)
  obtain ⟨H,hc',x,hx,hxH,herr⟩ :=
    (((tendsto_rpow_neg_atTop hv'.1).eventually (gt_mem_nhds hc)).and hi).exists
  have hxB : max 0 B < height x :=
    lt_of_not_ge fun h ↦ (herr.trans hc').not_ge (hmin x hx h)
  rw [max_lt_iff] at hxB
  exact ⟨x,⟨hx,herr.trans_le (Real.rpow_le_rpow_of_nonpos hxB.1 hxH
    (neg_nonpos.mpr hv'.1.le))⟩,hxB.2⟩

lemma MinUpper.le_ordinary (h : MinUpper P height error r)
    (hf : FiniteLevels P height) (hp : ∀ x, P x → 0 < error x) (hr : 0 < r) :
    (r : EReal) ≤ ordinaryExponent P height error :=
  h.le_uniform.trans (uniform_le_ordinary hf hp ((EReal.coe_pos.mpr hr).trans_le h.le_uniform))

lemma HasMinAsymptotic.ordinary (h : HasMinAsymptotic P height error r)
    (hf : FiniteLevels P height) (hr : 0 < r) :
    ordinaryExponent P height error = r :=
  (h.lower.ordinary_le hf).antisymm (h.upper.le_ordinary hf (fun _ ↦ h.lower.error_pos) hr)

/-! ## Transfer -/

section

variable {β : Type*} {Q : β → Prop} {height' error' : β → ℝ}

lemma MinLower.transfer (h : MinLower P height error r)
    (hf : ∀ y, Q y → ∃ x, P x ∧ height x ≤ height' y ∧ error x ≤ error' y) :
    MinLower Q height' error' r := by
  intro w hw
  filter_upwards [h w hw] with H hH y hy hyH
  obtain ⟨x,hx,hxy,herr⟩ := hf y hy
  exact (hH x hx (hxy.trans hyH)).trans herr

lemma MinUpper.transfer (h : MinUpper P height error r)
    (hf : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ height x ∧ error' y ≤ error x) :
    MinUpper Q height' error' r := by
  intro w hw
  filter_upwards [h w hw] with H hH
  obtain ⟨x,hx,hxH,hxw⟩ := hH
  obtain ⟨y,hy,hyx,herr⟩ := hf x hx
  exact ⟨y,hy,hyx.trans hxH,herr.trans hxw⟩

lemma HasMinAsymptotic.transfer (h : HasMinAsymptotic P height error r)
    (lo : ∀ y, Q y → ∃ x, P x ∧ height x ≤ height' y ∧ error x ≤ error' y)
    (hi : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ height x ∧ error' y ≤ error x) :
    HasMinAsymptotic Q height' error' r :=
  (h.lower.transfer lo).asymptotic (h.upper.transfer hi)

lemma MinLower.transfer_scaled (h : MinLower P height error r) {A C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hf : ∀ y, Q y → ∃ x, P x ∧ height x ≤ A * height' y ∧ error x ≤ C * error' y) :
    MinLower Q height' error' r := by
  apply of_const
  intro w hw
  refine ⟨C⁻¹ * A ^ (-w), by positivity, ?_⟩
  have ht : Tendsto (fun H ↦ A * H) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hA).mpr tendsto_id
  filter_upwards [ht.eventually (h w hw), eventually_ge_atTop 0] with H hH hpos y hy hyH
  obtain ⟨x,hx,hxy,herr⟩ := hf y hy
  rw [mul_assoc, ← Real.mul_rpow hA.le hpos, inv_mul_le_iff₀ hC]
  exact (hH x hx (hxy.trans (mul_le_mul_of_nonneg_left hyH hA.le))).trans herr

lemma MinUpper.transfer_scaled (h : MinUpper P height error r) {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C)
    (hf : ∀ x, P x → ∃ y, Q y ∧ height' y ≤ A * height x ∧ error' y ≤ C * error x) :
    MinUpper Q height' error' r := by
  apply of_scaled
  intro w hw
  refine ⟨A,C,hA,?_⟩
  filter_upwards [h w hw] with H hH
  obtain ⟨x,hx,hxH,hxw⟩ := hH
  obtain ⟨y,hy,hyx,herr⟩ := hf x hx
  exact ⟨y,hy,hyx.trans (mul_le_mul_of_nonneg_left hxH hA.le),
    herr.trans (mul_le_mul_of_nonneg_left hxw hC)⟩

end

/-- Multiplying error by height lowers the exponent by 1 if the
resulting exponent is nonnegative. -/
lemma HasMinAsymptotic.mul_height (h : HasMinAsymptotic P height error (1+r))
    (hp : ∀ x, P x → 1 ≤ height x) (hr : 0 ≤ r) :
    HasMinAsymptotic P height (fun x ↦ height x * error x) r := by
  have hp' : ∀ x, P x → 0 < height x := fun _ hx ↦ zero_lt_one.trans_le (hp _ hx)
  apply MinLower.asymptotic
  · apply MinLower.of_lower_bound hr hp'
    intro w hw
    obtain ⟨C,hC,lo⟩ := h.lower.lower_bound hp (1+w) (by linarith)
    refine ⟨C,hC,fun x hx ↦ ?_⟩
    specialize lo x hx
    rwa [show -(1+w) = -w - 1 by ring, Real.rpow_sub (hp' x hx), Real.rpow_one,
      ← mul_div_assoc, div_le_iff₀' (hp' x hx)] at lo
  · intro w hw
    filter_upwards [h.upper (1+w) (by linarith), eventually_gt_atTop 0] with H hH hpos
    obtain ⟨x,hx,hxH,hxw⟩ := hH
    rw [show -(1+w) = -w - 1 by ring, Real.rpow_sub hpos, Real.rpow_one, le_div_iff₀' hpos] at hxw
    exact ⟨x,hx,hxH,(mul_le_mul_of_nonneg_right hxH (h.lower.error_pos hx).le).trans hxw⟩

/-! ## Mahler exponents -/

variable {z : ℂ}

lemma mahlerType_le (h : ∀ᶠ d in atTop, mahlerExponent z d ≤ ((r * d : ℝ) : EReal)) :
    mahlerType z ≤ r := by
  refine limsup_le_of_le (h := ?_)
  filter_upwards [h, eventually_gt_atTop 0] with d hd hdpos
  rw [EReal.div_le_iff_le_mul (by exact_mod_cast hdpos) (by exact_mod_cast EReal.coe_ne_top (d : ℝ)), mul_comm]
  exact_mod_cast hd

lemma le_mahlerType (h : ∀ᶠ d : ℕ in atTop, ((r * d : ℝ) : EReal) ≤ mahlerExponent z d) :
    (r : EReal) ≤ mahlerType z := by
  rw [← limsup_const (f := (atTop : Filter ℕ)) (r : EReal)]
  refine limsup_le_limsup ?_
  filter_upwards [h, eventually_gt_atTop 0] with d hd hdpos
  rw [EReal.le_div_iff_mul_le (by exact_mod_cast hdpos) (by exact_mod_cast EReal.coe_ne_top (d : ℝ))]
  exact_mod_cast hd

lemma mahlerType_eq_one_of_forall (h : ∀ d : ℕ, 1 ≤ d → mahlerExponent z d = d) :
    mahlerType z = 1 := by
  have he : ∀ᶠ d in atTop, mahlerExponent z d = (((1:ℝ) * d : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    simpa using h d hd
  rw [← EReal.coe_one]
  exact (mahlerType_le (he.mono fun _ ↦ le_of_eq)).antisymm
    (le_mahlerType (he.mono fun _ ↦ ge_of_eq))

end OAI.NumberTheory.Transcendence.Arith
