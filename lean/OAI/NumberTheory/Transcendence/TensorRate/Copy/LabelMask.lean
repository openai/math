module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.SeparableMask

/-!
# A copying mask

Over any infinite field. The primary equations impose scalar linear relations
coordinatewise. Two pooled quadratic equations tighten them, first forcing the
new copies to match and then forcing the catalyst to agree.

C.f. Tensor.Flat.Mask (two readers, one recipient; single pooled equation
then suffices), OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Copy (similar mask, exact versions).
Related two-reader copying in OAI.LinearAlgebra.SpectralBooks.
Parts adapted from the gap calculations in OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Copy.
The mask is a sum of separable terms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask

open Tensor
open scoped Classical

variable {K S X I : Type} [Field K]

-- local-exponential separability with a size bound
def PureExponent (L : Layout S X) (f : X → ℤ) (r : ℕ) : Prop :=
  (∀ K : Type, ∀ [Field K], ∀ z : K, z ≠ 0 → L.Pure (fun x => z ^ (f x))) ∧
  ∀ x, |f x| ≤ r

namespace PureExponent

variable {L : Layout S X} {f g : X → ℤ} {r s : ℕ}

lemma mono (h : PureExponent L f r) (hrs : r ≤ s) : PureExponent L f s :=
  ⟨h.1, fun x => (h.2 x).trans (by exact_mod_cast hrs)⟩

lemma site {a} (hf : L.At a f) (hr : ∀ x, |f x| ≤ r) : PureExponent L f r :=
  ⟨fun _ _ z _ => (hf.then_apply (z ^ ·)).pure, hr⟩

lemma add (hf : PureExponent L f r) (hg : PureExponent L g s) : PureExponent L (fun x => f x + g x) (r+s) :=
  ⟨fun _ _ _ hz => ((hf.1 _ _ hz).mul (hg.1 _ _ hz)).congr
    fun _ => (zpow_add₀ hz ..).symm, fun x => by
    rw [Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (hf.2 x) (hg.2 x))⟩

lemma sub (hf : PureExponent L f r) (hg : PureExponent L g s) : PureExponent L (fun x => f x - g x) (r+s) := by
  simp only [sub_eq_add_neg]
  refine hf.add ⟨fun _ _ z hz => ?_, by simpa only [abs_neg] using hg.2⟩
  simpa only [inv_zpow, zpow_neg] using hg.1 _ _ (inv_ne_zero hz)

lemma sum [Fintype I] {f : I → X → ℤ} (hf : ∀ i, PureExponent L (f i) r) :
    PureExponent L (fun x => ∑ i, f i x) (Fintype.card I * r) := by
  rw [← Finset.card_univ]
  induction Finset.univ (α := I) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, zero_mul]
    exact ⟨fun _ _ _ _ => L.pure_const _, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      add_mul, one_mul]
    rw [add_comm _ r]
    exact (hf i).add ih

lemma stamp [Infinite K] (hf : PureExponent L f r) :
    SeparableMask K L (fun x => f x = 0) (bits (Fin (2*r+1))) := by
  obtain ⟨z,a,nz,h⟩ := array K r
  exact ⟨_,inferInstance,inferInstance,fun i x => a i * z i ^ f x,le_rfl,
    fun i => (L.pure_const _).mul (hf.1 _ _ (nz i)), fun x =>
      (h _ (hf.2 x)).trans (by congr)⟩

end PureExponent
/-! ## The test -/

variable {A B J : Type}
abbrev Table (A B J : Type) := (A → J) × (B → J) × (A → J)
abbrev sites (a : A → S) (b : B → S) (J : Type) : Layout S (Table A B J) :=
  (Layout.shared a J).prod ((Layout.shared b J).prod (Layout.shared a J))

lemma sites_supp {a : A → S} {b : B → S} {s : Finset S}
    (ha : ∀ i, a i ∈ s) (hb : ∀ j, b j ∈ s) : (sites a b J).supp ⊆ s :=
  (Layout.supp_prod ..).trans (Set.union_subset (legs_supp ha)
    ((Layout.supp_prod ..).trans (Set.union_subset (legs_supp hb) (legs_supp ha))))

lemma zero_variance {k : ℕ} [Fintype I] {g : Fin k → I → ℤ} {f : Fin k → ℤ}
    (h : (∑ d, ((∑ i, (g d i ^ 2 - f d ^ 2)) - 2*f d * ∑ i, (g d i - f d))) = 0) :
    ∀ d i, g d i = f d := by
  have : ∑ d, ∑ i, (g d i - f d)^2 = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  intro d i
  simpa [sub_eq_zero] using
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
      (this d (Finset.mem_univ _)) i (Finset.mem_univ _)

variable [Fintype A] [Fintype B]

section
variable (o : A) {k : ℕ} (v : J ↪ (Fin k → ℤ))

def test (x : Table A B J) : Prop :=
  let r i d := v (x.1 i) d
  let g j d := v (x.2.1 j) d
  let u i d := v (x.2.2 i) d
  (∀ d, (∑ j, (g j d - r o d)) - (∑ i, (u i d - u o d)) = 0) ∧
  (∑ d, ((∑ j, (g j d ^ 2 - r o d ^ 2)) -
      ∑ i, (2 * r i d * u i d - 2 * r o d * u o d))) = 0 ∧
  (∑ d, ∑ i, (u i d ^ 2 - u o d ^ 2)) = 0

lemma check (r : J) (g : B → J) (u : A → J) :
    test o v ((fun _ => r),g,u) ↔ (∀ j, g j = r) ∧ ∀ i i', u i = u i' := by
  constructor
  · rintro ⟨hl, hm, hu⟩
    dsimp at hl hm hu
    simp only [sub_eq_zero] at hl
    have hg : ∀ d j, v (g j) d = v r d := by
      apply zero_variance
      simp_rw [hl, Finset.mul_sum, mul_sub]
      exact hm
    have he : ∀ d i, v (u i) d = v (u o) d := by
      apply zero_variance
      simpa [← hl,hg] using hu -- simp target also
    exact ⟨fun j => v.injective (funext fun d => hg d j),
      fun i l => v.injective <| funext fun d => (he d i).trans (he d l).symm⟩
  · rintro ⟨g0,u0⟩
    have h : u = fun _ => u o := funext fun _ => u0 _ _
    rw [h]
    simp [test,g0]

-- Label size for an equation
omit [Fintype A] [Fintype B] in
lemma priced [Infinite K] {L : Layout S X}
    (C h : ℕ) {f : X → ℤ} (hf : PureExponent L f (C * 2^h)) :
    SeparableMask K L (fun x => f x = 0) (Real.logb 2 (2*C+1) + h) := by
  apply hf.stamp.mono
  rw [bits_eq,Fintype.card_fin]
  push_cast
  have e : (h:ℝ) = Real.logb 2 (2^h) := by
    rw [Real.logb_pow,Real.logb_self_eq_one,mul_one]; norm_num
  rw [e,← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := h)]

lemma account [Infinite K] (a : A → S) (b : B → S)
    (h : ℕ) (hv : ∀ j d, |v j d| ≤ 2 ^ h) :
    let C := (k+1)*(Fintype.card A * 4 + Fintype.card B * 2)
    SeparableMask K (sites a b J) (test o v)
      ((k+2)*Real.logb 2 (2*C+1) + (k+4)*h) := by
  intro C
  let L := sites a b J
  let l := Real.logb 2 (2*C+1)
  have cost : (k+2)*l + (k+4)*h =
      (Fintype.card (Fin k) : ℝ) * (l+h) +
        ((l + ((h+h : ℕ):ℝ)) + (l + ((h+h : ℕ):ℝ))) := by
    rw [Fintype.card_fin,Nat.cast_add]
    ring
  rw [cost]
  have r (i : A) : L.At (a i) (fun x => x.1 i) := fun _ _ e => e.1 i rfl
  have g (i : B) : L.At (b i) (fun x => x.2.1 i) := fun _ _ e => e.2.1 i rfl
  have u (i : A) : L.At (a i) (fun x => x.2.2 i) := fun _ _ e => e.2.2 i rfl
  have lin {s f} (d) (e : L.At s f) : PureExponent L (fun x => v (f x) d) (2^h) :=
    .site (e.then_apply (fun j => v j d)) (by push_cast; exact fun _ => hv ..)
  have quad {s f} (d) (e : L.At s f) : PureExponent L (fun x => v (f x) d ^ 2) (2^(h+h)) :=
    .site (e.then_apply (fun j => v j d ^ 2)) (fun x => by
      push_cast
      rw [pow_add, sq, abs_mul]
      gcongr <;> exact hv ..)
  have cross (i d) : PureExponent L (fun x => 2 * v (x.1 i) d * v (x.2.2 i) d) (2 * 2^(h+h)) :=
    .site (a := a i) (fun x y e => congrArg₂ (fun j l => 2 * v j d * v l d)
      (r i x y e) (u i x y e)) (fun x => by
      push_cast
      rw [mul_assoc, abs_mul, abs_mul, pow_add, abs_of_pos (by norm_num : (0:ℤ)<2)]
      gcongr <;> exact hv ..)
  unfold test
  refine SeparableMask.and (.all fun d => priced C h ?_) (.and
    (priced C (h+h) ?_) (priced C (h+h) ?_))
  · apply ((PureExponent.sum fun i => (lin d (g i)).sub (lin d (r o))).sub
      (PureExponent.sum fun i => (lin d (u i)).sub (lin d (u o)))).mono
    unfold C
    ring_nf
    omega
  · apply (PureExponent.sum fun d => (PureExponent.sum fun i => (quad d (g i)).sub (quad d (r o))).sub
      (PureExponent.sum fun i => (cross i d).sub (cross o d))).mono
    rw [Fintype.card_fin]
    unfold C
    ring_nf
    omega
  · apply (PureExponent.sum fun d => PureExponent.sum fun i => (quad d (u i)).sub (quad d (u o))).mono
    rw [Fintype.card_fin]
    unfold C
    ring_nf
    omega

end

lemma masks (K : Type) [Field K] [Infinite K]
    (a : A → S) (b : B → S) [Nonempty A] {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ∀ (J : Type) [Fintype J] [Nonempty J], ∃ P : Table A B J → Prop,
      (∀ r g u, P ((fun _ => r),g,u) ↔ (∀ j, g j = r) ∧ ∀ i i', u i = u i') ∧
      SeparableMask K (sites a b J) P ((1+ε)*bits J + c) := by
  obtain ⟨o⟩ := ‹Nonempty A›
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ε)
  have pos : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let C := (k+1)*(Fintype.card A * 4 + Fintype.card B * 2)
  let l := Real.logb 2 (2*C+1)
  refine ⟨(k+2)*l + (k+4), fun J _ _ => ?_⟩
  let h := ⌈bits J / k⌉₊
  obtain ⟨e⟩ : Nonempty (J ↪ (Fin k → Fin (2^h))) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have hk' : bits J ≤ ((h*k : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
    rw [bits_le_iff,Real.rpow_natCast] at hk'
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin, ← pow_mul]
    exact_mod_cast hk'
  let v : J ↪ (Fin k → ℤ) :=
    ⟨fun x d => (e x d).val, fun x y hxy =>
      e.injective <| funext fun d => Fin.ext (Int.ofNat_inj.mp (congrFun hxy d))⟩
  refine ⟨_,check o v,?_⟩
  have hv : ∀ j d, |v j d| ≤ 2^h := by
    intro j d
    change |((e j d).val:ℤ)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (e j d).isLt.le
  apply (account o v a b h hv).mono
  change (k+2)*l + _ ≤ _
  calc
    _ ≤ (k+2)*l + (k+4)*(bits J / k + 1) := by
      gcongr
      exact (Nat.ceil_lt_add_one (div_nonneg (bits_nonneg J) pos.le)).le
    _ ≤ _ := by
      have hlin : (k+4:ℝ) / k ≤ 1+ε :=
        (div_le_iff₀ pos).mpr (by linarith only [(div_lt_iff₀ hε).mp hk])
      simp only [div_eq_mul_inv] at hlin ⊢
      linarith only [mul_le_mul_of_nonneg_right hlin (bits_nonneg J)]

end OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask
