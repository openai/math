module

public import OAI.NumberTheory.Langlands.Tensor.TensorChange
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.BasicOps
import Mathlib.Data.EReal.Inv
import OAI.NumberTheory.Langlands.Tensor.Price.Compare

/-! # Change of prices for scores -/

namespace OAI.NumberTheory.Langlands.Tensor

variable {X Y K L α : Type} [Field K] [Field L]


public theorem Format.isBox_map_iff_injective [Nonempty X] {φ : X → Y}
    (h : Function.Injective φ) (A : Format X α) (s : Set α) :
    (A.map φ).IsBox s ↔ A.IsBox s := by

  refine ⟨fun hs i hi => hs i (fun y => ?_), fun hs => hs.map _⟩
  by_cases hy : y ∈ Set.range φ
  · obtain ⟨x,rfl⟩ := hy
    obtain ⟨j,hj,e⟩ := hi x
    exact ⟨j, hj, fun _ g => h g ▸ e⟩
  · obtain ⟨j,hj,_⟩ := hi (Classical.ofNonempty)
    exact ⟨j, hj, fun _ g => (hy ⟨_,g⟩).elim⟩

private theorem power_map {ι : Type} [Finite ι] (A : Format X α) (φ : X → Y) :
    (Format.pi fun _ : ι => A).map φ = Format.pi (fun _ : ι => A.map φ) := by
  apply Format.ext
  exact fun _ _ _ => ⟨fun h i x hx => h x hx i, fun h x hx i => h i x hx⟩

namespace Price

variable [Finite α]

public theorem along_score_injective [Nonempty X] (p : Price Y K) {φ : X → Y}
    (h : Function.Injective φ) (A : Format X α) (t : α → K) (σ : α → ℝ) :
    (p.along φ).score A t σ = p.score (A.map φ) t σ := by
  simp only [score, boxRates, along_eval, ← power_map,
    Format.isBox_map_iff_injective h]

public theorem over_score (p : Price X L) (f : K →+* L)
    (A : Format X α) (t : α → K) (σ : α → ℝ) :
    (p.over f).score A t σ = p.score A (f ∘ t) σ := by
  simp only [score, boxRates, over_eval, ind_finprod_comp]

variable {r : ℝ}

private theorem scale_mul_le (hr : 0 < r) (a b : WithBot ℝ) :
    (r : WithBot ℝ) * a ≤ r * b ↔ a ≤ b := by
  cases a <;> cases b <;> simp [hr.ne', ← WithBot.coe_mul, mul_le_mul_iff_right₀ hr]

private noncomputable def scaleIso (hr : 0 < r) : WithBot ℝ ≃o WithBot ℝ where
  toFun a := r * a
  invFun a := ↑(r⁻¹) * a
  left_inv a := by simp only [← mul_assoc, ← WithBot.coe_mul, inv_mul_cancel₀ hr.ne',
    WithBot.coe_one, one_mul]
  right_inv a := by simp only [← mul_assoc, ← WithBot.coe_mul, mul_inv_cancel₀ hr.ne',
    WithBot.coe_one, one_mul]
  map_rel_iff' := scale_mul_le hr _ _

private theorem scale_add (hr : 0 < r) (a : WithBot ℝ) (s : ℝ) :
    (r : WithBot ℝ) * (a + s) = r * a + ↑(r * s) := by
  cases a <;> simp [hr.ne', ← WithBot.coe_add, ← WithBot.coe_mul, mul_add]

private theorem scale_ineq (hr : 0 < r) (n b a : WithBot ℝ) (s : ℝ) :
    n * (r * b) ≤ r * a + ↑(r * s) ↔ n * b ≤ a + s := by
  rw [← scale_add hr, mul_left_comm, scale_mul_le hr]

private theorem scale_box (hr : 0 < r) (p : Price X K)
    (A : Format X α) (t : α → K) (σ : α → ℝ) (b : WithBot ℝ) :
    r * b ∈ (p.scale r).boxRates A t (fun i => r * σ i) ↔ b ∈ p.boxRates A t σ := by
  constructor
  · rintro ⟨ι,hf,hn,P,s,hP,hs,hw⟩
    obtain ⟨s,rfl⟩ : ∃ s', s = r * s' :=
      ⟨s / r, (mul_div_cancel₀ s hr.ne').symm⟩
    rw [scale_eval, scale_ineq hr] at hw
    refine ⟨ι,hf,hn,P,s,hP,fun i hi => ?_,hw⟩
    have h := hs i hi
    rw [← mul_finsum, mul_le_mul_iff_right₀ hr] at h
    exact h
  · rintro ⟨ι,hf,hn,P,s,hP,hs,hw⟩
    refine ⟨ι,hf,hn,P,r * s,hP,fun i hi => ?_,?_⟩
    · rw [← mul_finsum, mul_le_mul_iff_right₀ hr]
      exact hs i hi
    · rw [scale_eval, scale_ineq hr]
      exact hw

private theorem map_sup (e : WithBot ℝ ≃o WithBot ℝ) (s : Set (WithBot ℝ)) :
    sSup (e '' s) = e (sSup s) := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  by_cases hb : BddAbove s
  · exact (e.map_csSup' hn hb).symm
  · rw [WithBot.sSup_of_not_bddAbove (mt e.bddAbove_image.mp hb),
      WithBot.sSup_of_not_bddAbove hb, map_bot]

public theorem scale_score (p : Price X K) (hr : 0 < r)
    (A : Format X α) (t : α → K) (σ : α → ℝ) :
    (p.scale r).score A t (fun i => r * σ i) = r * p.score A t σ := by
  let e := scaleIso hr
  have eqn : (p.scale r).boxRates A t (fun i => r * σ i) = e '' p.boxRates A t σ := by
    ext b
    obtain ⟨b,rfl⟩ := e.surjective b
    exact (scale_box hr ..).trans (e.injective.mem_set_image).symm
  rw [score, eqn, map_sup]
  rfl

end Price
end OAI.NumberTheory.Langlands.Tensor

namespace OAI.NumberTheory.Langlands.Tensor

open Analysis.Langlands

public section

theorem ereal_mul_iSup {r : ℝ} (hr : 0 < r) {ι : Sort*} (f : ι → EReal) :
    (r : EReal) * (⨆ i, f i) = ⨆ i, (r : EReal) * f i := by
  have e {x y : EReal} : (r : EReal) * x ≤ y ↔ x ≤ y / r := by
    rw [EReal.le_div_iff_mul_le (by simpa using hr) (by simp), mul_comm]
  exact le_antisymm (e.mpr (iSup_le fun i => e.mp (le_iSup (fun j => (r : EReal) * f j) i)))
    (iSup_le fun i => mul_le_mul_of_nonneg_left (le_iSup f i) (by simpa using hr.le))

theorem wExtend_pos_mul {r : ℝ} (hr : 0 < r) (x : WithBot ℝ) :
    wExtend ((r : WithBot ℝ) * x) = (r : EReal) * wExtend x := by
  cases x with
  | bot => simp [hr.ne', EReal.mul_bot_of_pos, hr]
  | coe x => simp only [← WithBot.coe_mul, wExtend_coe, EReal.coe_mul]

variable {X Y K L α : Type} [Field K] [Field L]

theorem Price.over_total (p : Price X L) (f : K →+* L)
    (s : SFormat X α) (t : α → K) :
    (p.over f).total s t = p.total s (f ∘ t) := by
  simp only [total, over_score]
  rfl

theorem Price.along_total_injective [Nonempty X] (p : Price Y K) {φ : X → Y}
    (h : Function.Injective φ) (s : SFormat X α) (t : α → K) :
    (p.along φ).total s t = p.total (s.map φ) t := by
  simp only [total, SFormat.map_fmt, Format.isBox_map_iff_injective h, along_score_injective _ h]
  rfl

theorem Price.scale_total {r : ℝ} (p : Price X K) (hr : 0 < r)
    (s : SFormat X α) (t : α → K) :
    (p.scale r).total (s.scale r) t = r * p.total s t := by
  simp only [total, SFormat.scale_fmt, SFormat.scale_score, ereal_mul_iSup hr]
  exact iSup_congr fun b => iSup_congr fun _ => by
    rw [scale_score p hr _ _ (fun i : b => s.score i), wExtend_pos_mul hr]

end
end OAI.NumberTheory.Langlands.Tensor

/-! ## Change of units on sheets -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

variable {X Y A B C K L α : Type} [Field K] [Field L]

section
variable [SheetAPI]

theorem Price.Law.over_cost {p : Price X L} {τ} (hp : p.Law τ)
    (f : K →+* L) (x : Sheet X K) :
    (p.over f).cost x = p.cost (x.map f) := by
  rw [Sheet.map, hp.sheet.cost_mk]
  exact p.over_total ..

theorem Price.Law.along_cost_injective [Nonempty X] {p : Price Y K} {τ}
    (hp : p.Law τ) {φ : X → Y} (h : Function.Injective φ) (x : Sheet X K) :
    (p.along φ).cost x = p.cost (x.place φ) := by
  rw [Sheet.place, hp.sheet.cost_mk]
  exact p.along_total_injective h ..

end

variable [AddCommGroup X] [Module ℝ X]

namespace Sheet

def dilate (x : Sheet X A) (r : ℝ) : Sheet X A :=
  (x.place (r • ·)).scale r

@[simp] theorem dilate_one (x : Sheet X A) : x.dilate 1 = x := by
  simpa only [dilate, one_smul, scale_one] using! place_id x

theorem dilate_dilate (x : Sheet X A) (r s : ℝ) :
    (x.dilate r).dilate s = x.dilate (s * r) := by
  simp only [dilate, place_scale, place_place, scale_scale, smul_smul]

theorem dilate_map (x : Sheet X A) (f : A → B) (r : ℝ) :
    (x.map f).dilate r = (x.dilate r).map f := by
  simp only [dilate, place_map, scale_map]

theorem dilate_zipWith (x : Sheet X A) (y : Sheet X B) (f : A → B → C) (r : ℝ) :
    (x.zipWith y f).dilate r = (x.dilate r).zipWith (y.dilate r) f := by
  simp only [dilate, place_zipWith, scale_zipWith]

theorem dilate_translate (x : Sheet X A) (z : X) (r : ℝ) :
    (x.place (z + ·)).dilate r = (x.dilate r).place (r • z + ·) := by
  simp only [dilate, place_scale, place_place, smul_add]

theorem dilate_shift (x : Sheet X A) (c r : ℝ) :
    (x.shift c).dilate r = (x.dilate r).shift (r * c) := by
  simp only [dilate, place_shift, scale_shift]

end Sheet

theorem Price.Law.cost_dilate [SheetAPI] {p : Price X K} {τ} (hp : p.Law τ)
    (hh : p.Homogeneous) {r : ℝ} (hr : 0 < r) (x : Sheet X K) :
    p.cost (x.dilate r) = r * p.cost x := by
  rw [Sheet.dilate, Sheet.place, Sheet.scale_mk, hp.sheet.cost_mk]
  have hi : Function.Injective (fun z : X => r • z) := smul_right_injective X hr.ne'
  have h := p.along_total_injective hi (x.shape.scale r) x.val
  rw [hh r hr, p.scale_total hr] at h
  exact h.symm

end OAI.NumberTheory.Langlands.Tensor
