module

public import OAI.NumberTheory.Transcendence.Modularity.Residual

/-!
# p-adic closeness API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)

variable {p : Primes} {x y z w : ℂ}

variable {I : Type*}

@[simp]
lemma pnorm_ιp (p : Primes) (z : Qpbar p) :
    pnorm p (ιp p z) = ‖z‖ :=
  congrArg Norm.norm ((ιp p).symm_apply_apply z)

lemma pnorm_na (p : Primes) : IsNonarchimedean (pnorm p) := by
  intro x y
  rw [pnorm_def, map_add]
  exact IsUltrametricDist.isNonarchimedean_norm _ _

lemma pnorm_prime (p : Primes) : pnorm p (p.val : ℂ) = (p.val : ℝ)⁻¹ := by
  rw [pnorm_def, map_natCast]
  exact norm_p _ _

namespace Integral

lemma le (hx : Integral p x) : pnorm p x ≤ 1 := hx

@[simp]
lemma zero (p : Primes) : Integral p 0 := by
  simp [Integral]

@[simp]
lemma one (p : Primes) : Integral p 1 := by
  simp [Integral]

lemma natCast (p : Primes) (n : ℕ) : Integral p n :=
  (pnorm_na p).apply_natCast_le_one (by simp) (map_one _)

lemma intCast (p : Primes) (n : ℤ) : Integral p n :=
  (pnorm_na p).apply_intCast_le_one (by simp) (map_one _) (AbsoluteValue.map_neg _)

lemma add (hx : Integral p x) (hy : Integral p y) : Integral p (x + y) :=
  (pnorm_na p x y).trans (max_le hx hy)

lemma neg (hx : Integral p x) : Integral p (-x) := by
  rw [Integral, AbsoluteValue.map_neg]
  exact hx

lemma sub (hx : Integral p x) (hy : Integral p y) : Integral p (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma mul (hx : Integral p x) (hy : Integral p y) : Integral p (x * y) := by
  rw [Integral, map_mul]
  exact (mul_le_of_le_one_left ((pnorm p).nonneg _) hx).trans hy

lemma pow (hx : Integral p x) (n : ℕ) : Integral p (x ^ n) := by
  rw [Integral, map_pow]
  exact pow_le_one₀ ((pnorm p).nonneg _) hx

lemma sum {s : Finset I} {f : I → ℂ} (h : ∀ i ∈ s, Integral p (f i)) :
    Integral p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ add) (zero p) h

lemma prod {s : Finset I} {f : I → ℂ} (h : ∀ i ∈ s, Integral p (f i)) :
    Integral p (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ ↦ mul) (one p) h

end Integral

namespace Close

lemma lt (h : Close p x y) : pnorm p (x - y) < 1 := h

@[refl, simp]
lemma refl (x : ℂ) : Close p x x := by simp [Close]

@[symm]
lemma symm (h : Close p x y) : Close p y x := by
  rw [Close, ← neg_sub, AbsoluteValue.map_neg]
  exact h

lemma trans (h : Close p x y) (h' : Close p y z) : Close p x z := by
  rw [Close, ← sub_add_sub_cancel x y z]
  exact (pnorm_na p _ _).trans_lt (max_lt h h')

lemma equivalence : Equivalence (Close p) :=
  ⟨refl, symm, trans⟩

instance : Trans (Close p) (Close p) (Close p) := ⟨trans⟩

lemma add (h : Close p x y) (k : Close p z w) : Close p (x + z) (y + w) := by
  rw [Close, add_sub_add_comm]
  exact (pnorm_na p _ _).trans_lt (max_lt h k)

lemma neg (h : Close p x y) : Close p (-x) (-y) := by
  rw [Close, neg_sub_neg]
  exact h.symm

lemma sub (h : Close p x y) (k : Close p z w) : Close p (x - z) (y - w) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma integral (h : Close p x y) (hy : Integral p y) : Integral p x := by
  simpa only [sub_add_cancel] using Integral.add h.lt.le hy

lemma integral_iff (h : Close p x y) : Integral p x ↔ Integral p y :=
  ⟨h.symm.integral, h.integral⟩

lemma pnorm_eq (h : Close p x y) (hy : 1 ≤ pnorm p y) : pnorm p x = pnorm p y := by
  simpa only [sub_add_cancel] using (pnorm_na p).add_eq_right_of_lt (AbsoluteValue.map_neg _) (h.lt.trans_le hy)

lemma mul_left (h : Close p x y) (hz : Integral p z) : Close p (z * x) (z * y) := by
  rw [Close, ← mul_sub, map_mul]
  exact (mul_le_of_le_one_left ((pnorm p).nonneg _) hz).trans_lt h

lemma mul_right (h : Close p x y) (hz : Integral p z) : Close p (x * z) (y * z) := by
  rw [mul_comm, mul_comm y]
  exact h.mul_left hz

lemma mul (h : Close p x y) (k : Close p z w) (hx : Integral p x) (hz : Integral p z) :
    Close p (x * z) (y * w) :=
  (h.mul_right hz).trans (k.mul_left <| h.symm.integral hx)

lemma pow (h : Close p x y) (n : ℕ) (hx : Integral p x) : Close p (x ^ n) (y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h (hx.pow _) hx

lemma sum {s : Finset I} {f g : I → ℂ} (h : ∀ i ∈ s, Close p (f i) (g i)) :
    Close p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma prod {s : Finset I} {f g : I → ℂ} (h : ∀ i ∈ s, Close p (f i) (g i))
    (hf : ∀ i ∈ s, Integral p (f i)) :
    Close p (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hf' := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self ..))
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) hf')
      (hf i (Finset.mem_insert_self ..)) (Integral.prod hf')

end Close

open IsLocalRing

/-- `ιp` restricted to the valuation ring. -/
def oToC (p : Primes) : OBar p →+* ℂ :=
  (ιp p).toRingHom.comp (integers _).subtype

lemma oToC_apply (x : OBar p) : oToC p x = ιp p x.val := rfl

lemma oToC_injective (p : Primes) : Function.Injective (oToC p) :=
  (ιp p).injective.comp Subtype.val_injective

@[simp]
lemma pnorm_oToC (x : OBar p) : pnorm p (oToC p x) = ‖x‖ :=
  pnorm_ιp p x.val

lemma integral_oToC (x : OBar p) : Integral p (oToC p x) :=
  (pnorm_oToC x).trans_le x.prop

lemma mem_range_oToC : x ∈ (oToC p).range ↔ Integral p x :=
  ⟨by rintro ⟨x, rfl⟩; exact integral_oToC x,
    fun h ↦ ⟨⟨(ιp p).symm x, h⟩, (ιp p).apply_symm_apply x⟩⟩

lemma Integral.exists_oToC (h : Integral p x) : ∃ y, oToC p y = x :=
  mem_range_oToC.mpr h

lemma close_oToC {x y : OBar p} :
    Close p (oToC p x) (oToC p y) ↔ residue _ x = residue _ y := by
  rw [Close, ← map_sub, pnorm_oToC, residue_eq_iff_norm]

namespace Red

variable {a b : ZMod p}

lemma exists_oToC (h : Red p x a) :
    ∃ y, oToC p y = x ∧ residue _ y = algebraMap _ _ a := h

lemma oToC_iff {x : OBar p} :
    Red p (oToC p x) a ↔ residue _ x = algebraMap _ _ a := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← oToC_injective p hy]
  · exact fun h ↦ ⟨_, rfl, h⟩

lemma integral (h : Red p x a) : Integral p x := by
  obtain ⟨x, rfl, _⟩ := h.exists_oToC
  exact integral_oToC x

lemma close_iff (hx : Red p x a) (hy : Red p y b) :
    Close p x y ↔ a = b := by
  obtain ⟨x, rfl, rx⟩ := hx.exists_oToC
  obtain ⟨y, rfl, ry⟩ := hy.exists_oToC
  rw [close_oToC, rx, ry]
  exact (algebraMap (ZMod p) (kBar p)).injective.eq_iff

lemma close (hx : Red p x a) (hy : Red p y a) : Close p x y :=
  (hx.close_iff hy).mpr rfl

lemma unique (hx : Red p x a) (hy : Red p x b) : a = b :=
  (hx.close_iff hy).mp (Close.refl _)

end Red

lemma Close.red {a : ZMod p} (h : Close p x y) (hy : Red p y a) :
    Red p x a := by
  obtain ⟨x, rfl⟩ := (h.integral hy.integral).exists_oToC
  obtain ⟨y, rfl, ry⟩ := hy.exists_oToC
  exact Red.oToC_iff.mpr ((close_oToC.mp h).trans ry)

namespace Red

variable {a b : ZMod p}

lemma iff (hy : Red p y a) : Red p x a ↔ Close p x y :=
  ⟨fun hx ↦ hx.close hy, fun h ↦ h.red hy⟩

lemma natCast (p : Primes) (n : ℕ) : Red p n n := by
  rw [← map_natCast (oToC p), oToC_iff, map_natCast, map_natCast]

lemma intCast (p : Primes) (n : ℤ) : Red p n n := by
  rw [← map_intCast (oToC p), oToC_iff, map_intCast, map_intCast]

lemma zero (p : Primes) : Red p 0 0 := by
  simpa using natCast p 0

lemma one (p : Primes) : Red p 1 1 := by
  simpa using natCast p 1

lemma ofNat (p : Primes) (n : ℕ) [n.AtLeastTwo] : Red p ofNat(n) ofNat(n) :=
  natCast p n

lemma val (a : ZMod p) : Red p a.val a := by
  simpa using natCast p a.val

lemma zero_iff : Red p x 0 ↔ pnorm p x < 1 := by
  rw [(zero p).iff, Close, sub_zero]

lemma pnorm_eq_one_iff (h : Red p x a) : pnorm p x = 1 ↔ a ≠ 0 := by
  have : pnorm p x = 1 ↔ ¬ pnorm p x < 1 :=
    ⟨fun e ↦ e.ge.not_gt, fun hn ↦ h.integral.le.antisymm (not_lt.mp hn)⟩
  rw [this, ← zero_iff]
  exact not_congr ⟨fun h' ↦ h.unique h', fun e ↦ e ▸ h⟩

lemma pnorm_eq_one (h : Red p x a) (ha : a ≠ 0) : pnorm p x = 1 :=
  h.pnorm_eq_one_iff.mpr ha

lemma add (hx : Red p x a) (hy : Red p y b) : Red p (x + y) (a + b) := by
  obtain ⟨x, rfl, rx⟩ := hx.exists_oToC
  obtain ⟨y, rfl, ry⟩ := hy.exists_oToC
  rw [← map_add, oToC_iff, map_add, rx, ry, map_add]

lemma neg (hx : Red p x a) : Red p (-x) (-a) := by
  obtain ⟨x, rfl, rx⟩ := hx.exists_oToC
  rw [← map_neg, oToC_iff, map_neg, rx, map_neg]

lemma sub (hx : Red p x a) (hy : Red p y b) : Red p (x - y) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma mul (hx : Red p x a) (hy : Red p y b) : Red p (x * y) (a * b) := by
  obtain ⟨x, rfl, rx⟩ := hx.exists_oToC
  obtain ⟨y, rfl, ry⟩ := hy.exists_oToC
  rw [← map_mul, oToC_iff, map_mul, rx, ry, map_mul]

lemma pow (hx : Red p x a) (n : ℕ) : Red p (x ^ n) (a ^ n) := by
  obtain ⟨x, rfl, rx⟩ := hx.exists_oToC
  rw [← map_pow, oToC_iff, map_pow, rx, map_pow]

lemma inv (hx : Red p x a) (ha : a ≠ 0) : Red p (x⁻¹) (a⁻¹) := by
  have ex := hx.pnorm_eq_one ha
  obtain ⟨bx, rfl, rx⟩ := hx.exists_oToC
  rw [pnorm_oToC] at ex
  obtain ⟨u, rfl⟩ := isUnit_iff_norm.mpr ex
  rw [← map_units_inv, oToC_iff, map_units_inv, rx, map_inv₀]

lemma div (hx : Red p x a) (hy : Red p y b) (hb : b ≠ 0) : Red p (x / y) (a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul (hy.inv hb)

lemma sum {s : Finset I} {f : I → ℂ} {g : I → ZMod p} (h : ∀ i ∈ s, Red p (f i) (g i)) :
    Red p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero p
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

lemma prod {s : Finset I} {f : I → ℂ} {g : I → ZMod p} (h : ∀ i ∈ s, Red p (f i) (g i)) :
    Red p (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one p
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self ..))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Red

end OAI.NumberTheory.Transcendence.Modularity
