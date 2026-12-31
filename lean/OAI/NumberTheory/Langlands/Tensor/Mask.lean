module

public import OAI.NumberTheory.Langlands.Tensor.Move
public import OAI.NumberTheory.Langlands.Tensor.Amortize
public import Mathlib.Algebra.Polynomial.Monic

noncomputable section

/-!
# An integer identity for filtering by a bounded sum

For a word of length `n` over `{0,...,L}`, the test whether all letters
equal `z` can be written as a sum over words of "frequencies" on
`{0,...,L}`, with each term depending only on the dot product of
the words. All coefficients are integers.

For one letter `w`, consider

  ∏_{0≤j≤L,j≠z} (X^w - X^j)

(up to sign). Its evaluation on the target letter is monic up to
sign; on the others it vanishes. Take the product over letters
and extract the appropriate coefficient. As a polynomial in the
variables X^w, its multidegree is bounded by L. This gives the
identity. (Integral version in place of scalar interpolation, so
it works over finite fields and with nonarchimedean costs.)
-/

namespace OAI.NumberTheory.Langlands.Tensor

open Polynomial

private def factor (z i : ℕ) : Polynomial (Polynomial ℤ) :=
  if i < z then X - C (X ^ i) else C (X ^ i) - X

private theorem degree_bound (z : ℕ) (s : Finset ℕ) :
    (∏ i ∈ s, factor z i).natDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm]
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ ih)
    unfold factor
    split <;> refine (natDegree_sub_le ..).trans ?_ <;> simp

private theorem monic (z i : ℕ) (hne : i ≠ z) :
    ((factor z i).eval (X ^ z)).Monic := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [factor, ite_eq_left h, eval_sub, eval_X, eval_C]
    exact (monic_X_pow _).sub_of_left (by simpa using h)
  · rw [factor, ite_eq_right (not_lt_of_ge h.le), eval_sub, eval_X, eval_C]
    exact (monic_X_pow _).sub_of_left (by simpa using h)

public theorem word_filter (n L z : ℕ) (hz : z ≤ L) :
    ∃ c : (Fin n → Fin (L+1)) → ℕ → ℤ,
      ∀ w : Fin n → ℕ, (∀ k, w k ≤ L) →
        ∑ j, c j (∑ k, w k * (j k).val) = if ∀ k, w k = z then 1 else 0 := by
  let s := (Finset.range (L+1)).erase z
  let P := ∏ i ∈ s, factor z i
  have hcard : s.card = L := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hz))]
    simp
  have hdeg : P.natDegree < L+1 :=
    Nat.lt_succ_of_le ((degree_bound z s).trans_eq hcard)
  have eval (w : ℕ) : P.eval (X ^ w) =
      ∑ i : Fin (L+1), P.coeff i * X ^ (w*i.val) := by
    rw [eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    simp only [pow_mul]
  let Q := (P.eval (X ^ z)) ^ n
  have hQ : Q.Monic := by
    unfold Q P
    rw [eval_prod]
    exact (monic_prod_of_monic _ _ (fun i hi => monic _ _ (Finset.mem_erase.mp hi).1)).pow n
  refine ⟨fun j l => ((∏ k, P.coeff (j k)) * X ^ l).coeff Q.natDegree, ?_⟩
  intro w hw
  trans (∏ k, P.eval (X ^ w k)).coeff Q.natDegree
  · simp only [eval, Fintype.prod_sum, finsetSum_coeff, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  split
  · rename_i h
    simpa only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (show ((P.eval (X ^ z)) ^ n).coeff Q.natDegree = 1 from hQ.coeff_natDegree)
  · rename_i h
    obtain ⟨k,hk⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ k), coeff_zero]
    unfold P
    rw [eval_prod]
    have hmem : w k ∈ s :=
      Finset.mem_erase.mpr ⟨hk, Finset.mem_range.mpr (Nat.lt_succ_of_le (hw k))⟩
    apply Finset.prod_eq_zero hmem
    unfold factor
    split <;> simp

end OAI.NumberTheory.Langlands.Tensor

public section

/-! # Cost of integer-weight filters with shared tags -/

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Field K]

theorem Tariff.charge_intCast_le (τ : Tariff K) (hna : τ.side = 0) (n : ℤ) :
    τ.charge (n : K) ≤ 0 := by
  have nat (k : ℕ) : τ.charge (k : K) ≤ 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (τ.charge_add_nonarch hna ..).trans (sup_le ih τ.charge_one.le)
  cases n with
  | ofNat k =>
    change τ.charge ((k : ℤ) : K) ≤ 0
    rw [Int.cast_natCast]; exact nat k
  | negSucc k =>
    rw [show Int.negSucc k = -(↑(k+1 : ℕ) : ℤ) from rfl,
      Int.cast_neg, τ.charge_neg, Int.cast_natCast]
    exact nat (k+1)

namespace Price.WeakLaw

variable {α : Type} [Finite α]
variable {p : Price X K} {τ : Tariff K} (hp : p.WeakLaw τ)

include hp

/-- Sum of box filters indexed by a tag readable on s, with scalar coefficients. -/
theorem sum_mask_le (hna : τ.side = 0)
    {A : Format X α} {s} (hs : Finset.Nonempty s)
    {J : Type} [Fintype J] (t : α → K) (c : J → K)
    (hc : ∀ j, τ.charge (c j) ≤ 0)
    {P} (hP : ((Format.diag (α := J) s hs).prod A).IsBox P)
    [DecidablePred (· ∈ P)] :
    p.eval A (fun a => ∑ j, if (j,a) ∈ P then c j * t a else 0) ≤
      p.eval A t + ↑(p.width τ s * Real.log (Nat.card J)) := by
  let D := Format.diag (α := J) s hs
  let v : J × α → K := fun i => if i ∈ P then c i.1 * t i.2 else 0
  have k : p.eval A (fun a => ∑ j, v (j,a)) ≤ p.eval (D.prod A) v := by
    simpa [hna, finsum_eq_sum_of_fintype] using hp.discard D A v
  have cut : p.eval (D.prod A) v ≤ p.eval D c + p.eval A t := by
    rw [← hp.prod]
    exact hp.box hP _
  refine k.trans (cut.trans ?_)
  rw [add_comm]
  apply add_le_add_right
  unfold D
  rw [hp.diag]
  simpa [hna] using soft_le (hp.param_nonneg s) hc

/-- More generally, if each (tag, row) gets a "bucket" in H, with
box fibers, we may use an integer coefficient depending on the tag
and bucket, paying a further ordinary sum over buckets. -/
theorem bucket_le (hna : τ.side = 0)
    {A : Format X α} {s} (hs : Finset.Nonempty s)
    {J H : Type} [Fintype J] [Finite H]
    (t : α → K) (c : J → H → ℤ) (b : J × α → H)
    (hb : ∀ l, ((Format.diag s hs).prod A).IsBox {i | b i = l})
    {r} (hr : Finset.Nonempty r) (hA : A.On r) :
    p.eval A (fun a => (∑ j, (c j (b (j,a)) : K)) * t a) ≤
      p.eval A t + ↑(p.width τ s * Real.log (Nat.card J))
        + ↑(p.width τ r * Real.log (Nat.card H)) := by
  classical
  let v (l : H) (a : α) := ∑ j, if b (j,a) = l then (c j l : K) * t a else 0
  have k (l) : p.eval A (v l) ≤ p.eval A t + ↑(p.width τ s * Real.log (Nat.card J)) := by
    simpa [v] using hp.sum_mask_le hna hs t (fun j => ↑(c j l))
      (fun _ => τ.charge_intCast_le hna _) (hb l)
  have u (a) : ∑ᶠ l, v l a = (∑ j, (c j (b (j,a)) : K)) * t a := by
    let := Fintype.ofFinite H
    simp only [v, finsum_eq_sum_of_fintype]
    rw [Finset.sum_comm]
    simp [Finset.sum_mul]
  have z := (hp.sum_le r hr hA v).trans (soft_le (hp.sum_param_nonneg r) k)
  simpa [hna,u] using z

end Price.WeakLaw
end OAI.NumberTheory.Langlands.Tensor

/-! # Filtering by a bounded weight sum, at diagonal cost -/

namespace OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw

variable {X K : Type} [Field K] {α : Type} [Finite α]
variable {p : Price X K} {τ : Tariff K} {A : Format X α}

open Finset

/-- Filter by one value of a sum of nonnegative weights readable locally.
The cost is at most one shared tag, of size the a priori range of the sum. -/
theorem mask_weight (hp : p.WeakLaw τ) (hna : τ.side = 0)
    (t : α → K)
    {s : Finset X} (hs : s.Nonempty) {ι : Type} [Fintype ι]
    (w : ι → α → ℕ)
    (hw : ∀ i, ∃ x ∈ s, ∀ a b, A.eqAt x a b → w i a = w i b)
    (L : ℕ) (hL : ∀ a, ∑ i, w i a ≤ L) (z : ℕ) :
    p.eval A (fun a => if ∑ i, w i a = z then t a else 0)
      ≤ p.eval A t + ↑(p.width τ s * Real.log (L+1)) := by
  classical
  let W (a) := ∑ i, w i a
  let u (a) := if W a = z then t a else 0
  change p.eval A u ≤ _
  by_cases hz : z ≤ L
  swap
  · have e : u = 0 := funext fun a => ite_eq_right (fun (h : W a = z) => hz (h ▸ hL a))
    rw [hp.bot_iff.mpr e]
    exact bot_le
  let r := A.support ∪ s
  have hA : A.On r := A.on_support.mono subset_union_left
  apply price_amortize_log (p.width τ r * Nat.card ι) (L*L)
  intro n _
  obtain ⟨c,hc⟩ := word_filter n L z hz
  let J := Fin n → Fin (L+1)
  let H := ι → Fin (n*(L*L)+1)
  let B (j : J) (a : Fin n → α) (i : ι) := ∑ k, w i (a k) * (j k).val
  have bd (j a i) : B j a i < n*(L*L)+1 := by
    apply Nat.lt_succ_of_le
    have g (k) : w i (a k) ≤ L :=
      le_trans (single_le_sum (f := fun i => w i (a k)) (fun _ _ => Nat.zero_le _)
        (mem_univ i)) (hL (a k))
    simpa using sum_le_sum (s := univ)
      (fun k _ => Nat.mul_le_mul (g k) (Nat.le_of_lt_succ (j k).isLt))
  let b : J × (Fin n → α) → H := fun v i => ⟨B v.1 v.2 i,bd ..⟩
  have hb (l) : ((Format.diag s hs).prod (A.pow n)).IsBox {v | b v = l} := by
    rintro ⟨j,a⟩ h
    change b (j,a) = l
    funext i
    obtain ⟨x,hx,e⟩ := hw i
    obtain ⟨⟨j',a'⟩,he,hj,ha⟩ := h x
    change b (j',a') = l at he
    cases hj hx
    rw [← he]
    apply Fin.ext
    change B j a i = B j a' i
    exact sum_congr rfl fun k _ => by rw [e _ _ (ha k)]
  let d (j : J) (l : H) := c j (∑ i, (l i).val)
  have eq (a : Fin n → α) :
      (∑ j, (d j (b (j,a)) : K)) * tpow t n a = tpow u n a := by
    have coeff (j : J) : d j (b (j,a)) = c j (∑ k, W (a k) * (j k).val) := by
      simp only [d,b,B,W,sum_mul]
      rw [sum_comm]
    simp only [coeff, ← Int.cast_sum]
    rw [hc (fun k => W (a k)) (fun _ => hL _)]
    simp only [tpow,tpi,finprod_eq_prod_of_fintype]
    split
    · rename_i h
      simp [u,h]
    · rename_i h
      obtain ⟨k,hk⟩ := not_forall.mp h
      rw [Int.cast_zero, zero_mul]
      exact (prod_eq_zero (mem_univ k) (ite_eq_right hk)).symm
  have q := hp.bucket_le hna hs (tpow t n) d b hb (hs.mono subset_union_right)
    (Format.On.pi (fun _ => hA))
  simp only [eq] at q
  rw [hp.eval_pow, hp.eval_pow] at q
  have eJ : Real.log (Nat.card J) = n * Real.log (L+1) := by
    simp [J,Nat.card_eq_fintype_card, Real.log_pow]
  have eH : Real.log (Nat.card H) = Nat.card ι * Real.log (n * (L * L) + 1) := by
    simp [H,Nat.card_eq_fintype_card, Real.log_pow]
  rw [eJ,eH,mul_left_comm (p.width τ s) (n:ℝ),WithBot.coe_mul (n:ℝ),
    ← mul_assoc (p.width τ r)] at q
  rw [← WithBot.coe_natCast, coe_mul_add, Nat.cast_mul]
  rwa [WithBot.coe_natCast] at *

end OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw

/-! # Integer-weight filters and faces -/

namespace OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw

variable {X K : Type} [Field K] {α : Type} [Finite α]
variable {p : Price X K} {τ : Tariff K} {A : Format X α}

open Finset

theorem mask_int (hp : p.WeakLaw τ) (hna : τ.side = 0)
    (t : α → K)
    {s : Finset X} (hs : s.Nonempty) {ι : Type} [Fintype ι]
    (w : ι → α → ℤ)
    (hw : ∀ i, ∃ x ∈ s, ∀ a b, A.eqAt x a b → w i a = w i b)
    (L : ℕ) (hL : ∀ i a, |w i a| ≤ L) :
    p.eval A (fun a => if ∑ i, w i a = 0 then t a else 0)
      ≤ p.eval A t + ↑(p.width τ s * Real.log (↑L * (2 * Fintype.card ι) + 1)) := by
  let v (i a) := (w i a + L).toNat
  have hv (i) : ∃ x ∈ s, ∀ a b, A.eqAt x a b → v i a = v i b := by
    obtain ⟨x,hx,k⟩ := hw i
    exact ⟨x,hx,fun a b h => by unfold v; rw [k _ _ h]⟩
  have bd (a) : ∑ i, v i a ≤ L * (2 * Fintype.card ι) := by
    calc
      _ ≤ ∑ _i : ι, L * 2 := by
        apply sum_le_sum
        intro i _
        have := (abs_le.mp (hL i a)).2
        unfold v
        omega
      _ = _ := by simp; ring
  have eq (a) : ∑ i, v i a = Fintype.card ι * L ↔ ∑ i, w i a = 0 := by
    have val (i) : (v i a : ℤ) = w i a + L :=
      Int.toNat_of_nonneg (by have := (abs_le.mp (hL i a)).1; omega)
    rw [← Int.ofNat_inj]
    simp [val, sum_add_distrib]
  simpa only [eq, Nat.cast_mul, Nat.cast_ofNat] using
    hp.mask_weight hna t hs v hv _ bd (Fintype.card ι * L)

/-- Face lemma in integer weights, zero level. -/
theorem face_int (hp : p.WeakLaw τ) (hna : τ.side = 0)
    (t : α → K)
    {s : Finset X} (hs : s.Nonempty) {ι : Type} [Fintype ι]
    (w : ι → α → ℤ)
    (hw : ∀ i, ∃ x ∈ s, ∀ a b, A.eqAt x a b → w i a = w i b)
    (hw0 : ∀ a, t a ≠ 0 → 0 ≤ ∑ i, w i a) :
    p.eval A (fun a => if ∑ i, w i a = 0 then t a else 0) ≤ p.eval A t := by
  obtain ⟨L,hL⟩ : ∃ L : ℕ, ∀ i a, |w i a| ≤ L := by
    obtain ⟨z,h⟩ := (Set.finite_range (fun a : ι × α => |w a.1 a.2|)).bddAbove
    exact ⟨z.toNat,fun i a => le_trans (h ⟨(i,a),rfl⟩) (Int.self_le_toNat _)⟩
  let u (a) := if ∑ i, w i a = 0 then t a else 0
  apply price_amortize_log (p.width τ s) (L * (2 * Fintype.card ι))
  intro n _
  let v (i) (a : Fin n → α) := ∑ k, w i (a k)
  have hv (i) : ∃ x ∈ s, ∀ a b, (A.pow n).eqAt x a b → v i a = v i b := by
    obtain ⟨x,hx,k⟩ := hw i
    exact ⟨x,hx,fun _ _ h => sum_congr rfl fun j _ => k _ _ (h j)⟩
  have bd (i a) : |v i a| ≤ (↑(n*L) : ℤ) := calc
    _ ≤ ∑ k, |w i (a k)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _k : Fin n, (L : ℤ) := sum_le_sum fun _ _ => hL _ _
    _ = _ := by simp
  have eq (a) : (if ∑ i, v i a = 0 then tpow t n a else 0) = tpow u n a := by
    simp only [v, tpow, tpi, finprod_eq_prod_of_fintype]
    by_cases hz : ∀ k, t (a k) ≠ 0
    swap
    · push Not at hz
      obtain ⟨k,hk⟩ := hz
      have hu : u (a k) = 0 := by simp [u,hk]
      rw [prod_eq_zero (mem_univ k) hk, prod_eq_zero (mem_univ k) hu, ite_self]
    have nn (k) : 0 ≤ ∑ i, w i (a k) := hw0 _ (hz k)
    rw [sum_comm]
    simp only [sum_eq_zero_iff_of_nonneg (s := univ) (fun k _ => nn k), mem_univ,true_implies]
    split
    · rename_i h
      simp [u,h]
    · rename_i h
      obtain ⟨k,hk⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ k) (ite_eq_right hk)).symm
  have h := hp.mask_int hna (tpow t n) hs v hv (n*L) bd
  simp only [eq, Nat.cast_mul, hp.eval_pow, mul_assoc] at h
  push_cast
  exact h

end OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw
