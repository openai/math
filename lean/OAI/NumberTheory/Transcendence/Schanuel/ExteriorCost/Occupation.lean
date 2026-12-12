module

public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Midpoint
public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Limit
import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade

/-!
# Occupation sectors of the exterior tensor

Labeling each sector by its occupation number bounds the logarithm of the sum of its weighted
contributions. These bounds yield `SwitchLimit` by isolating the sector with one excitation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost

open Tensor Tensor.Flat PeriodRelations.Score Presentation
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped Classical RealInnerProductSpace

open Logistic Partition

namespace Occupation

abbrev Levels (d : ℕ) := Fin (d+1)

variable {d : ℕ}

def soft (r : ℝ) (f : Levels d → ℝ) := r * log (∑ k, exp (f k / r))

lemma soft_le {r t : ℝ} (hr : 0 < r) (f : Levels d → ℝ) :
    soft r f ≤ t ↔ ∑ k, exp ((f k - t)/r) ≤ 1 := by
  simp_rw [sub_div,exp_sub,← Finset.sum_div]
  rw [div_le_iff₀ (exp_pos _), one_mul, ← log_le_iff_le_exp (by positivity),
    le_div_iff₀' hr]
  rfl

lemma soft_mono {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (f : Levels d → ℝ) :
    soft r f ≤ soft R f := by
  have h := (soft_le (hr.trans_le hR) f).mp le_rfl
  rw [soft_le hr]
  refine le_trans (Finset.sum_le_sum fun k hk => exp_le_exp.mpr ?_) h
  have ht := (Finset.single_le_sum (fun _ _ => (exp_pos _).le) hk).trans h
  rw [exp_le_one_iff, div_le_iff₀ (hr.trans_le hR),zero_mul] at ht
  rw [div_le_div_iff₀ hr (hr.trans_le hR)]
  exact mul_le_mul_of_nonpos_left hR ht

lemma series_one (d : ℕ) : ∑ k : Levels d, exp (-(k.val:ℝ)-1) ≤ 1 := by
  set x := exp (-1)
  have hx : 0 < x := exp_pos _
  have h2 : x ≤ 1/2 := by
    rw [show x = (exp 1)⁻¹ from exp_neg 1, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  have e (k : ℕ) : exp (-(k:ℝ)-1) = x^k * x := by
    rw [show -(k:ℝ)-1 = k*(-1)+(-1) by ring, exp_add, exp_nat_mul]
  simp_rw [e,← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by linarith : x ≠ 1), div_mul_eq_mul_div,
    div_le_iff_of_neg (by linarith)]
  linarith [mul_nonneg (pow_nonneg hx.le (d+1)) hx.le]

lemma soft_discount {r R δ : ℝ} (hr : 0 < r) (hR : r ≤ R) (hδ : R-r ≤ δ)
    (f : Levels d → ℝ) :
    soft R (fun k => f k - δ * k.val) ≤ soft r f + δ := by
  have hpos := hr.trans_le hR
  let a := r/R
  let b := (R-r)/R
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := div_nonneg (by linarith) hpos.le
  have e : a + b = 1 := by unfold a b; field_simp; ring
  have hh := (soft_le hr f).mp le_rfl
  have ht := add_le_add (mul_le_mul_of_nonneg_left hh ha)
    (mul_le_mul_of_nonneg_left (series_one d) hb)
  rw [mul_one,mul_one,e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at ht
  rw [soft_le hpos]
  refine le_trans (Finset.sum_le_sum fun k _ => le_trans ?_
    (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb e)) ht
  rw [exp_le_exp, smul_eq_mul,smul_eq_mul]
  dsimp [a,b]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hδ (show (0:ℝ) ≤ k.val by positivity)]

lemma wire_nonzero (Y : Type) [Nonempty Y] : wire Y ℂ ≠ 0 := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact Function.ne_iff.mpr ⟨(y,y),by simp [wire]⟩

lemma wire_plain {v : Profile} (hv : v.Tight) (x y : Plane)
    (Y : Type) [Fintype Y] [Nonempty Y] :
    fee v (Layout.wire x y Y) (wire Y ℂ) 0 = dist x y * log (Fintype.card Y) := by
  rw [fee_plain, v.wire_eq, hv, log_rpow (by norm_num),
    bits, Nat.card_eq_fintype_card, logb, mul_assoc,
    div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']

def toll (x y : Plane) (i : Levels d × Levels d) := -(dist x y * i.1.val)

lemma toll_score (x y : Plane) : IsScore (Layout.wire x y (Levels d)) (toll x y) :=
  .of_at (a := x) (fun _ _ h => by unfold toll; rw [h.1 rfl])

lemma toll_fee {v : Profile} (hv : v.Tight) (x y : Plane) (d) :
    fee v (Layout.wire x y (Levels d)) (wire _ ℂ) (toll x y) ≤ dist x y := by
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with he|hp
  · rw [show (@toll d x y) = 0 by ext; simp [toll,← he]]
    rw [wire_plain hv, ← he, zero_mul]
  rw [fee_diag v (toll_score x y) (wire_support ..) (by rwa [hv]) (fun i => (i,i))
    (fun _ _ => congrArg Prod.fst) ?_ ?_, hv]
  · apply (soft_le hp _).mpr
    have e (k : Levels d) : (toll x y (k,k)-dist x y)/dist x y = -(k.val:ℝ)-1 := by
      unfold toll; dsimp; field_simp
    simpa only [e] using (series_one d)
  · rintro ⟨i,j⟩; simp [wire]
  · intro a ha i j h
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact h.1 rfl
    · exact h.2 rfl

/-! ### Slices -/

def level (x : Col d) : Levels d := ⟨hammingWeight x, Nat.lt_succ_iff.mpr (hammingWeight_le x)⟩

lemma level_merge (P : Ports d) (h : wedgeTensor d P ≠ 0) :
    level P.2.1 + level P.2.2 = level P.1 := by
  ext
  simp [Fin.val_add,level,((wedgeTensor_iff P).mp h).hammingWeight_add,hammingWeight_le]

def slice (k : Levels d) (P : Ports d) : ℂ :=
  if level P.1 = k then wedgeTensor d P else 0

lemma slice_iff (k : Levels d) (P) :
    slice k P ≠ 0 ↔ hammingWeight P.1 = k.val ∧ Merge P.2.1 P.2.2 P.1 := by
  simp [slice, ← wedgeTensor_iff,Fin.ext_iff,level]

abbrev sets (k : Levels d) := Finset.univ.powersetCard k.val (α := Fin d)

abbrev States (k : Levels d) := ↥(sets k)

lemma states_card (k : Levels d) : Fintype.card (States k) = d.choose k := by
  simp [States,sets]

lemma states_exist (k : Levels d) : Nonempty (States k) :=
  Fintype.card_pos_iff.mp (by rw [states_card]; exact Nat.choose_pos (by omega))

def encode {k : Levels d} (i : States k) : Col d :=
  fun a => if a ∈ i.val then 1 else 0

lemma encode_injective (k : Levels d) : Function.Injective (@encode d k) := by
  intro i j e
  ext a
  have h := congrFun e a
  simp only [encode] at h
  split_ifs at h <;> simp_all

@[simp] lemma encode_level {k : Levels d} (i : States k) : level (encode i) = k := by
  ext
  have h := (Finset.mem_powersetCard.mp i.property).2
  simp [level,hammingWeight,encode,apply_ite,h]

lemma merge_zero_iff (x z : Col d) : Merge x 0 z ↔ x = z :=
  ⟨fun h => by simpa using h.add, by rintro rfl; exact merge_zero x⟩

lemma slice_encode {k : Levels d} (i j : States k) :
    wire (States k) ℂ (i,j) = slice k (encode i,encode j,0) := by
  simp [wire,slice,wedgeTensor,merge_zero_iff,(encode_injective k).eq_iff,eq_comm]

lemma slice_nonzero (k : Levels d) : slice k ≠ 0 := by
  obtain ⟨i⟩ := states_exist k
  exact Function.ne_iff.mpr ⟨(encode i,encode i,0),by rw [← slice_encode]; simp [wire]⟩

def prices (v : Profile) (d) (x y z : Plane) (s : ℝ) (k : Levels d) :=
  fee v (stage d x y z) (slice k) (bill 0 (-s))

lemma prices_lower {v : Profile} (hv : v.Tight) (x y z : Plane) (s : ℝ) (k : Levels d) :
    dist z x * log (d.choose k) ≤ prices v d x y z s k := by
  have := states_exist k
  rw [← states_card k, ← wire_plain hv]
  refine fee_of_rate_le (wire_nonzero _) (rate_pull v (bill_score ..)
    (f := fun p => (encode p.1,encode p.2,0))
    (fun _ _ _ h => ⟨fun e => congrArg encode (h.1 e),
      fun e => congrArg encode (h.2 e), fun _ => rfl⟩)
    (fun _ => slice_encode ..) ?_)
  simp [bill]

lemma hammingWeight_zero_only (x : Col d) (h : hammingWeight x = 0) : x = 0 := by
  simpa [hammingWeight,Finset.sum_eq_zero_iff_of_nonneg,funext_iff] using h

lemma prices_zero (v : Profile) (d) (x y z : Plane) (s : ℝ) :
    prices v d x y z s 0 = 0 := by
  rw [prices, fee_spot v (bill_score ..) (slice_nonzero _) (0,0,0)]
  · simp [bill]
  · rintro ⟨z,x,y⟩ h
    obtain ⟨hz,hm⟩ := (slice_iff _ _).mp h
    have hxy := Nat.add_eq_zero_iff.mp (hm.hammingWeight_add.trans hz)
    exact Prod.ext (hammingWeight_zero_only _ hz) (Prod.ext (hammingWeight_zero_only _ hxy.1) (hammingWeight_zero_only _ hxy.2))

section switch

lemma merge_zero_iff' (y z : Col d) : Merge 0 y z ↔ y = z := by
  rw [← merge_zero_iff]
  exact ⟨Merge.flip,Merge.flip⟩

lemma slice_one (hd : 0 < d) (z x y : Col d) :
    slice (first d) (z,x,y) =
      if (∃ i, z = blade i) ∧ ((x = z ∧ y = 0) ∨ (x = 0 ∧ y = z))
      then 1 else 0 := by
  simp only [← hammingWeight_eq_one]
  by_cases h : hammingWeight z = 1
  · simp [slice,Fin.ext_iff,level,h,first_val hd,wedgeTensor]
    by_cases hx : x = 0
    · simp [hx,merge_zero_iff']
      grind
    by_cases hy : y = 0
    · simp [hy,hx,merge_zero_iff]
    have hn : ¬ Merge x y z := fun hm => by
      have := mt (hammingWeight_zero_only x) hx
      have := mt (hammingWeight_zero_only y) hy
      have := hm.hammingWeight_add
      omega
    simp [hn,hx,hy]
  · simp [h,slice,Fin.ext_iff,level,first_val hd]

lemma fee_inject {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y}
    {T : X → ℂ} {U : Y → ℂ} {s : X → ℝ} {t : Y → ℝ} {f : X → Y}
    (v : Profile) (hs : IsScore L s) (ht : IsScore M t)
    (hf : L.Local M f) (hi : Function.Injective f)
    (he : ∀ x, T x = U (f x)) (hr : ∀ y, U y ≠ 0 → y ∈ range f)
    (hq : ∀ x, s x = t (f x)) :
    fee v M U t = fee v L T s := by
  apply congrArg log
  refine le_antisymm (rate_push v hf hs ?_ (fun x _ => (hq x).ge))
    (rate_pull v ht hf he (fun x _ => (hq x).le))
  intro y
  by_cases hy : y ∈ range f
  · obtain ⟨x,rfl⟩ := hy
    simp [hi.eq_iff,he]
  · have hn (x) : f x ≠ y := fun e => hy ⟨x,e⟩
    simpa [hn] using (not_ne_iff.mp (mt (hr y) hy))

variable {X : Type}

def fill (e : X ≃ Fin d) : Option X → Col d
  | some i => blade (e i)
  | none => 0

lemma blade_nz (i : Fin d) : blade i ≠ 0 := fun he => by simpa using congrFun he i

lemma fill_injective (e : X ≃ Fin d) : Function.Injective (fill e) := by
  rintro (_|_) (_|_) <;> simp [fill,blade_injective.eq_iff,blade_nz,Ne.symm (blade_nz _)]

lemma prices_one (hd : 0 < d) (v : Profile) [Fintype X] [Nonempty X]
    (e : X ≃ Fin d) (side : Side) (h t u s : ℝ) :
    prices v d (wall t) (wall u) (side.hub h) s (first d) = switchCost v X side h t u s := by
  let f (w : X × Option X × Option X) : Ports d :=
    (blade (e w.1), fill e w.2.1, fill e w.2.2)
  refine fee_inject v (isScore_switchTensor ..) (bill_score ..) (f := f) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ _ h => ⟨fun a => congrArg (fun i => blade (e i)) (h.1 a),
      fun a => congrArg (fill e) (h.2.1 a), fun a => congrArg (fill e) (h.2.2 a)⟩
  · rintro ⟨i,p,q⟩ ⟨j,p',q'⟩
    simp [f, blade_injective.eq_iff,(fill_injective e).eq_iff]
  · rintro ⟨i,p,q⟩
    have h0 (p) : fill e p = 0 ↔ p = none :=
      ⟨fun h => fill_injective e h, by rintro rfl; rfl⟩
    have hi (p) : fill e p = blade (e i) ↔ p = some i :=
      ⟨fun h => fill_injective e h, by rintro rfl; rfl⟩
    simp [f,slice_one hd,switchTensor,hi,h0]
  · rintro ⟨z,x,y⟩ h
    rw [slice_one hd] at h
    replace h := of_not_not (fun hn => h (ite_eq_right hn))
    obtain ⟨⟨i,rfl⟩,h⟩ := h
    obtain ⟨i,rfl⟩ := e.surjective i
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(i,some i,none),rfl⟩
    · exact ⟨(i,none,some i),rfl⟩
  · rintro ⟨i,p,_|_⟩ <;> simp [bill,f,switchScore,fill]

end switch

/-! ### Paying for slices -/

def plus (p : Levels d → ℝ) (b : ℝ) : Levels d → ℝ :=
  fun k => p k + b*k.val

lemma slice_fee (v : Profile) (x y z : Plane) (s b : ℝ) (k : Levels d) :
    fee v (stage d x y z) (slice k) (bill b (-s+b)) =
      plus (prices v d x y z s) b k := by
  rw [plus, prices, ← fee_shift _ _ (slice_nonzero k)]
  refine fee_congr _ (bill_score ..) ((bill_score ..).add (.const _ _)) (fun P h => ?_)
  obtain ⟨hw,hm⟩ := (slice_iff _ _).mp h
  rw [← hw, ← hm.hammingWeight_add,Nat.cast_add,bill,bill]
  ring

lemma stage_support (x y z : Plane) (d) :
    (stage d x y z).supp ⊆ ({z,x,y} : Finset Plane) :=
  (Layout.supp_prod _ _).trans (union_subset
    ((Layout.supp_atom ..).trans (singleton_subset_iff.mpr (by simp)))
    ((wire_support x y _).trans (by simp)))

lemma wedgeCost_le (v : Profile) (x y z : Plane) (s b : ℝ) (d)
    (hw : 0 < v.overhead {z,x,y}) :
    wedgeCost v x y z b (-s+b) d ≤
      soft (v.overhead {z,x,y}) (plus (prices v d x y z s) b) := by
  have e : ∑ k : Levels d, slice k = wedgeTensor d := by ext; simp [slice]
  rw [wedgeCost, ← e]
  exact fee_sum_sharp (bill_score ..) (stage_support ..) hw (by rw [e]; exact wedgeTensor_nonzero _)
    (fun k _ => (slice_fee ..).le)

abbrev Tags (d) := Levels d × Levels d

def tagTensor (k : Levels d) (c : Tags d) : ℂ := if c = (k,k) then 1 else 0

lemma tagTensor_nonzero (k : Levels d) : tagTensor k ≠ 0 :=
  Function.ne_iff.mpr ⟨(k,k),by simp [tagTensor]⟩

def marked (k : Levels d) := tmul (slice k) (tagTensor k)

lemma product_nonzero {X Y : Type} {t : X → ℂ} {u : Y → ℂ} (ht : t ≠ 0) (hu : u ≠ 0) :
    tmul t u ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

def sectorLayout (x y z : Plane) (d) : Layout Plane (Ports d × Tags d) :=
  (stage d x y z).prod (Layout.wire x y (Levels d))

lemma sectorLayout_support (x y z : Plane) (d) :
    (sectorLayout x y z d).supp ⊆ ({z,x,y} : Finset Plane) :=
  (Layout.supp_prod ..).trans (union_subset (stage_support ..)
    ((wire_support ..).trans (by simp)))

lemma marked_labels (k : Levels d) {P} {c} (h : marked k (P,c) ≠ 0) :
    level P.1 = k ∧ c = (k,k) := by
  obtain ⟨hs,hp⟩ := mul_ne_zero_iff.mp h
  exact ⟨Fin.ext ((slice_iff _ _).mp hs).1, by simpa [tagTensor] using hp⟩

lemma marked_block (x y z : Plane) (d) :
    Profile.Block {z,x,y} (sectorLayout x y z d) marked := by
  rintro a ha i j ⟨P,c⟩ ⟨Q,c'⟩ h hi hj
  obtain ⟨ei,rfl⟩ := marked_labels i hi
  obtain ⟨ej,rfl⟩ := marked_labels j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · rw [← ei, ← ej]
    exact congrArg level (h.1.1 rfl)
  · exact h.2.1 rfl
  · exact h.2.2 rfl

def sectorSum (d) := ∑ k : Levels d, marked k

lemma sectorSum_apply (P : Ports d) (c : Tags d) :
    sectorSum d (P,c) = wedgeTensor d P * tagTensor (level P.1) c := by
  simp [sectorSum, marked, slice]

lemma sectorSum_nonzero (d) : sectorSum d ≠ 0 := by
  obtain ⟨P,hP⟩ := Function.ne_iff.mp (wedgeTensor_nonzero d)
  exact Function.ne_iff.mpr ⟨(P,(level P.1,level P.1)),by simpa [sectorSum_apply,tagTensor]⟩

lemma sectorSum_fee (v : Profile) (x y z : Plane) (s b : ℝ) (d)
    (hw : 0 < v.overhead {z,x,y}) :
    fee v (sectorLayout x y z d) (sectorSum d) (fun w => bill b (-s+b) w.1 + 0) =
      soft (v.overhead {z,x,y}) (plus (prices v d x y z s) b) := by
  have hs := bill_score x y z b (-s+b) d
  have hz := IsScore.const (Layout.wire x y (Levels d)) 0
  have e (k : Levels d) :
      fee v (sectorLayout x y z d) (marked k) (fun w => bill b (-s+b) w.1 + 0) =
        plus (prices v d x y z s) b k := by
    rw [sectorLayout,marked,fee_mul v hs hz (slice_nonzero _) (tagTensor_nonzero _),
      fee_spot v hz (tagTensor_nonzero _) (k,k) (by simp [tagTensor]), add_zero,slice_fee]
  have he : IsScore (sectorLayout x y z d) (fun w => bill b (-s+b) w.1 + 0) := hs.prod hz
  rw [sectorSum, fee_direct he (sectorLayout_support ..) hw (marked_block x y z d)
    (fun k => product_nonzero (slice_nonzero k) (tagTensor_nonzero k))]
  simp only [e,soft]

/-- Each wire copies one sender weight; the receiver infers the total
from that plus its own weight. -/
def postX (P : Ports d) (c : Tags d) : Tags d :=
  (level P.2.1, c.2 - level P.2.2)

def postY (P : Ports d) (c : Tags d) : Tags d :=
  (level P.2.2, c.1 - level P.2.1)

lemma post_tagTensor (P : Ports d) (c : Tags d) (h : wedgeTensor d P ≠ 0) :
    tagTensor (level P.1) c =
      wire _ ℂ (postX P c) * wire _ ℂ (postY P c) := by
  have hx := level_merge P h
  have hy := (add_comm _ _).trans hx
  simp only [tagTensor,Prod.ext_iff,wire,postX,postY,eq_sub_iff_add_eq,hx,hy]
  split_ifs <;> grind

lemma soft_le_charge {v : Profile} (hv : v.Tight) (x y z : Plane) (s b δ : ℝ)
    (hδ : dist x y ≤ δ) (d) (hw : 0 < v.overhead {z,x,y}) :
    soft (v.overhead {z,x,y}) (plus (prices v d x y z s) b) ≤
      wedgeCost v x y z (b+δ) (-s+(b+δ)) d + 2*δ := by
  have hx := toll_score (d := d) x y
  have hy := toll_score (d := d) y x
  have hs := bill_score x y z (b+δ) (-s+(b+δ)) d
  rw [← sectorSum_fee v x y z s b d hw, two_mul, wedgeCost]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add ((toll_fee hv x y d).trans hδ)
    ((toll_fee hv y x d).trans (by rwa [dist_comm]))))
  rw [← fee_mul v hx hy (wire_nonzero _) (wire_nonzero _),
    ← fee_mul v hs (hx.prod hy) (wedgeTensor_nonzero _) (product_nonzero (wire_nonzero _) (wire_nonzero _))]
  refine fee_of_rate_le (sectorSum_nonzero d) (rate_pull v (hs.prod (hx.prod hy))
    (f := fun w => (w.1,postX w.1 w.2,postY w.1 w.2)) ?_ ?_ ?_)
  · exact fun _ _ _ h => ⟨h.1, ⟨fun e => congrArg level (h.1.2.1 e),
      fun e => congrArg₂ (· - ·) (h.2.2 e) (congrArg level (h.1.2.2 e))⟩,
      fun e => congrArg level (h.1.2.2 e),
      fun e => congrArg₂ (· - ·) (h.2.1 e) (congrArg level (h.1.2.1 e))⟩
  · rintro ⟨P,c⟩
    by_cases h : wedgeTensor d P = 0
    · simp [sectorSum_apply,h]
    simp [sectorSum_apply,post_tagTensor P c h]
  · rintro ⟨P,c⟩ _
    dsimp [bill,toll,postX,postY,level]
    rw [dist_comm y x]
    linarith [mul_le_mul_of_nonneg_right hδ
      (show (0:ℝ) ≤ hammingWeight P.2.1 + (hammingWeight P.2.2 : ℝ) by positivity)]

def cost := 2 + log 4

lemma sandwich {v : Profile} (hv : v.Tight) (hc : Conic v)
    (x y z : Plane) (s b : ℝ) (hd : 0 < d) {h δ : ℝ} (hh : 0 < h)
    (hw : h ≤ v.overhead {z,x,y}) (hg : dist x y ≤ δ) (hw' : v.overhead {z,x,y} - h ≤ δ) :
    soft h (plus (prices v d x y z s) b) ∈
      Icc
        (d * trio (x,b + -δ) (y,-s+(b + -δ)) (z,0) - cost * δ)
        (d * trio (x,b + δ) (y,-s+(b + δ)) (z,0) + cost * δ) := by
  have hp := hh.trans_le hw
  have herr := mul_le_mul_of_nonneg_right hg (log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  unfold cost
  constructor
  · have e := soft_discount hh hw hw' (plus (prices v d x y z s) b)
    have eq (p : Levels d → ℝ) :
        (fun k => plus p b k - δ * k.val) = plus p (b + -δ) := by ext; unfold plus; ring
    rw [eq] at e
    have e' := (wedgeCost_le v x y z s _ d hp).trans e
    linarith only [e', herr, dist_nonneg.trans hg,
      (abs_le.mp (wedgeTensor_error hv hc x y z (b + -δ) (-s+(b + -δ)) hd)).1]
  · refine (soft_mono hh hw _).trans ((soft_le_charge hv x y z s b δ hg d hp).trans ?_)
    linarith only [herr,(abs_le.mp (wedgeTensor_error hv hc x y z (b+δ) (-s+(b+δ)) hd)).2]

lemma compare_all {v : Profile} (hv : v.Tight) (hc : Conic v)
    (side : Side) (t u s : ℝ) (hd : 0 < d) {h : ℝ} (hh : 0 < h) :
    Compare (prices v d (wall t) (wall u) (side.hub h) s) h t u s cost := by
  have hl (y : ℝ) : h ≤ dist (side.hub h) (wall y) := by
    rw [side.dist_hub_wall]
    exact le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hu (y : ℝ) : dist (side.hub h) (wall y) ≤ h + |y| := by
    simpa only [abs_of_pos hh] using side.dist_hub_wall_le h y
  have hg : dist (wall t) (wall u) ≤ slack t u := by rw [dist_wall]; exact abs_sub _ _
  have hw : v.overhead {side.hub h, wall t, wall u} ∈ Icc h (h+slack t u) := by
    rw [hv.overhead, Cap.width_triangle, perim3, dist_comm (wall u)]
    unfold slack at *
    constructor
    · linarith [hl t, hl u, dist_nonneg (x := wall t) (y := wall u)]
    · linarith [hu t,hu u]
  have e (μ : ℝ) := sandwich hv hc _ _ _ s (-h * strike d μ) hd hh hw.1 hg
    (sub_le_iff_le_add'.mpr hw.2)
  have ez (p : Levels d → ℝ) (μ : ℝ) : soft h (plus p (-h*strike d μ)) = logZ p h μ := rfl
  simp only [Set.mem_Icc,trio_hub,ez] at e
  refine ⟨⟨prices_zero ..,fun k => ?_⟩,fun μ => ?_,fun μ => ?_⟩
  · refine le_trans ?_ (prices_lower hv _ _ _ _ k)
    apply mul_le_mul_of_nonneg_right (hl t)
    apply log_nonneg
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos (by omega : k.val ≤ d))
  · unfold base
    linarith only [(e μ).1]
  · unfold base
    linarith only [(e μ).2]

theorem sectorBounds : SectorBounds cost := by
  intro v hv hc X _ _ side h t u s
  exact ⟨_,fun hh => ⟨compare_all hv hc side t u s Fintype.card_pos hh,
    prices_one Fintype.card_pos v (Fintype.equivFin X) ..⟩⟩

end Occupation

theorem SwitchLimit.of_estimates : SwitchLimit := switchLimit_of_sectorBounds Occupation.sectorBounds

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost
