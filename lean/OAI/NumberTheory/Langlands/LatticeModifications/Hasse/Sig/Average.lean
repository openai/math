module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Price
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Positive averaging with discount

The operator (qId − transitions) has positive inverse by minimum
principle in the state variable. Its row at the root determines positive
integral weights after clearing denominators.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig

open Finset

namespace Discount

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] {K : Type} [Field K]
  [LinearOrder K] [IsStrictOrderedRing K]

def op (g : I → J → I) (q : K) : (I → K) →ₗ[K] (I → K) where
  toFun a i := q * a i - ∑ j, a (g i j)
  map_add' a b := by ext; simp [sum_add_distrib]; ring
  map_smul' c a := by ext; simp [← mul_sum]; ring

lemma minimum (g : I → J → I) {q : K} (h : Fintype.card J < q) {a : I → K}
    (ha : ∀ i, 0 ≤ op g q a i) (i : I) : 0 ≤ a i := by
  obtain ⟨k,-,hk⟩ := exists_min_image univ a univ_nonempty
  refine (nonneg_of_mul_nonneg_right ?_ (sub_pos.mpr h)).trans (hk i (mem_univ _))
  rw [sub_mul, sub_nonneg]
  calc
    _ = ∑ _j : J, a k := by simp
    _ ≤ ∑ j, a (g k j) := sum_le_sum (fun _ _ => hk _ (mem_univ _))
    _ ≤ q * a k := sub_nonneg.mp (ha k)

lemma bijective (g : I → J → I) {q : K} (h : Fintype.card J < q) :
    Function.Bijective (op g q) := by
  suffices Function.Injective (op g q) from
    ⟨this, LinearMap.surjective_of_injective this⟩
  intro a b e
  ext i
  apply le_antisymm
  · exact sub_nonneg.mp (minimum g h (a := b-a) (by simp [e]) i)
  · exact sub_nonneg.mp (minimum g h (a := a-b) (by simp [e]) i)

end Discount
variable {b n q : ℕ} (s : Sig b n)

/-- Integral weights annihilate the discounted coboundary on
potentials vanishing at the root. -/
structure Weights (s : Sig b n) (q : ℕ) where
  w : s.State → ℕ
  pos : ∀ i, 0 < w i
  cancel : ∀ a : s.State → ℚ, a ⊤ = 0 →
    ∑ i, w i * ((q : ℚ) * a i - ∑ j, a (s.go i j)) = 0

lemma clearDens {I : Type} [Fintype I] (r : I → ℚ) (h : ∀ i, 0 < r i) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ w : ℕ, w = d * r i := by
  let d := ∏ i, (r i).den
  refine ⟨d, prod_pos (fun _ _ => Rat.den_pos _), fun i => ?_⟩
  obtain ⟨e, he⟩ : (r i).den ∣ d := dvd_prod_of_mem _ (mem_univ i)
  refine ⟨e * (r i).num.toNat, ?_⟩
  rw [he, mul_comm (r i).den, Nat.cast_mul, Nat.cast_mul, mul_assoc,
    Rat.den_mul_eq_num, ← Int.cast_natCast (n := (r i).num.toNat),
    Int.toNat_of_nonneg (Rat.num_nonneg.mpr (h i).le)]

lemma weights (hq : 2*b < q) : Nonempty (s.Weights q) := by
  classical
  have h : (Fintype.card (Fin (2*b)) : ℚ) < q := by rw [Fintype.card_fin]; exact_mod_cast hq
  let L := Discount.op s.go (q : ℚ)
  let e := LinearEquiv.ofBijective L (Discount.bijective _ h)
  let r i := e.symm (Pi.single i 1) ⊤
  have hr (i) : 0 < r i := by
    let x := e.symm (Pi.single i 1)
    have hx : L x = Pi.single i 1 := e.apply_symm_apply _
    have hL (k) : 0 ≤ L x k := by rw [hx, Pi.single_apply]; split <;> simp
    have xpos := Discount.minimum _ h hL
    have hi : 0 < x i := by
      refine lt_of_le_of_ne (xpos i) fun he => ?_
      have : L x i ≤ 0 := by
        apply sub_nonpos.mpr
        rw [← he, mul_zero]
        exact sum_nonneg (fun _ _ => xpos _)
      norm_num [hx] at this
    change 0 < x ⊤
    refine lt_of_le_of_ne (xpos _) fun he => ?_
    have z (w : Word b) : x (s.run w) ≤ 0 := by
      induction w with
      | nil => exact he.ge
      | cons j w ih =>
        rw [run_cons]
        refine le_trans (single_le_sum (f := fun j => x (s.go (s.run w) j))
          (fun _ _ => xpos _) (mem_univ j)) ?_
        exact (sub_nonneg.mp (hL _)).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) ih)
    obtain ⟨w,-,rfl⟩ := s.reach i
    exact hi.not_ge (z w)
  obtain ⟨d, hd, hex⟩ := clearDens r hr
  choose w hw using hex
  refine ⟨w, fun i => ?_, fun a ha => ?_⟩
  · have : (0 : ℚ) < w i := by rw [hw]; exact mul_pos (by positivity) (hr i)
    exact_mod_cast this
  · have sum : e a = ∑ i, (e a i) • (Pi.single i 1 : s.State → ℚ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have aux := e.symm_apply_apply a
    rw [sum] at aux
    have z : ∑ i, r i * e a i = 0 := calc
      _ = ∑ i, e a i * r i := sum_congr rfl (fun _ _ => mul_comm ..)
      _ = 0 := by
        simpa only [r, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ha] using
          congrFun aux ⊤
    change ∑ i, w i * e a i = 0
    simp_rw [hw, mul_assoc, ← mul_sum, z, mul_zero]

namespace Weights

variable {s} (w : s.Weights q)

def N : ℕ := ∑ i, w.w i

lemma N_pos : 0 < w.N :=
  sum_pos (fun _ _ => w.pos _) univ_nonempty

/-- Use to average section classes or fees. -/
lemma average {V : Type*} [AddCommGroup V] [Module ℚ V]
    (hq : 0 < q) (a δ : s.State → V) (H : V) (ha : a ⊤ = 0)
    (hd : ∀ i, q • (δ i - H) = q • a i - ∑ j, a (s.go i j)) :
    ∑ i, w.w i • δ i = w.N • H := by
  apply sub_eq_zero.mp
  rw [N, sum_smul, ← sum_sub_distrib]
  simp_rw [← smul_sub]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro f
  apply mul_left_cancel₀ (show (q : ℚ) ≠ 0 by positivity)
  rw [mul_zero, map_sum, mul_sum, ← w.cancel (fun i => f (a i)) (by simp [ha])]
  apply sum_congr rfl
  intro i _
  have h := congrArg f (hd i)
  simp only [map_sub, map_sum, map_nsmul, nsmul_eq_mul] at h ⊢
  rw [← h, mul_left_comm]

lemma average_fee {q' : ℝ} (B : s.Budget q') (hq : 1 < q') (eq : q' = q) :
    ∑ i, (w.w i : ℝ) * ∑ j, B.fee i j =
      w.N * ((q'-1)/q' * B.normal) := by
  subst q'
  let H := ((q : ℝ)-1)/q * B.normal
  let δ i := ∑ j, B.fee i j
  let a i := B.gain i - B.gain ⊤
  simp only [← nsmul_eq_mul]
  have p : (0 : ℝ) < q := zero_lt_one.trans hq
  apply average w (by exact_mod_cast p) a δ H (sub_self _)
  intro i
  have h : (q : ℝ) * B.gain i =
      (q : ℝ) * δ i + (B.gain ⊤ + ∑ j, B.gain (s.go i j)) := by
    rw [B.recurs i, mul_add, mul_inv_cancel_left₀ p.ne']
  have hH : (q : ℝ) * H = (q - (2*(b : ℝ)+1)) * B.gain ⊤ := by
    have : (q : ℝ) - 1 ≠ 0 := (sub_pos.mpr hq).ne'
    unfold H Budget.normal
    field_simp
  simp only [a, nsmul_eq_mul, mul_sub, hH, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, h]
  ring

end Weights

lemma exists_budget (q : ℝ) (h : 2 * (b : ℝ) + 1 < q)
    (f : s.State → Fin (2*b) → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    ∃ B : s.Budget q, B.fee = f := by
  let g i (j : Option (Fin (2*b))) := j.elim ⊤ (s.go i)
  have hq : (Fintype.card (Option (Fin (2*b))) : ℝ) < q := by simpa using h
  have p : 0 < q := lt_of_le_of_lt (by positivity) h
  obtain ⟨x, hx⟩ := (Discount.bijective g hq).surjective (fun i => q * ∑ j, f i j)
  have hx0 : ∀ i, 0 ≤ Discount.op g q x i := by
    rw [hx]
    exact fun i => mul_nonneg p.le (sum_nonneg (fun _ _ => hf ..))
  refine ⟨⟨f, hf, x, Discount.minimum _ hq hx0, fun i => ?_⟩, rfl⟩
  apply mul_left_cancel₀ p.ne'
  rw [mul_add, mul_inv_cancel_left₀ p.ne']
  have := congrFun hx i
  change q * x i - ∑ j, x (g i j) = _ at this
  rw [Fintype.sum_option] at this
  exact sub_eq_iff_eq_add.mp this

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig
