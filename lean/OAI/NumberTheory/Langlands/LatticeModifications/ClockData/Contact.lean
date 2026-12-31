module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Contact volume numerical identities

Shifts, homogeneity, continuity, leading term. See `ContactDefs`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData
open Finset

variable {Leg : Type} (c : ClockData Leg) [Fintype Leg]
variable {R : Type*} [Field R]

lemma contact_eq [Fintype c.ContactIndex] (w H : c.Panel → R) (j : R) :
    c.contact w H j =
      ∑ a : c.ContactIndex, j ^ (c.totalDim + c.ctOrder a) * c.ctCoeff a w H := by
  simp only [contact, contactRed, mul_sum, pow_add, ← mul_assoc]
  congr 2
  exact Subsingleton.elim ..

lemma ctRR_factor [Algebra ℝ R] (r : Leg → ℝ) (w : c.Panel → R) (x : c.Jump → R) (j : R) :
    c.ctRR r w x j = j ^ c.totalDim * c.ctRed r w x j := by
  rw [ctRR, ctRed, contact, mul_div_assoc]

@[simp] lemma ctOrder_zero : c.ctOrder 0 = 0 := by simp [ctOrder]

lemma ctOrder_eq_zero (a : c.ContactIndex) : c.ctOrder a = 0 ↔ a = 0 := by
  simp [ctOrder, funext_iff]

lemma ctOrder_add (a : c.ContactIndex) :
    c.ctOrder a + ∑ i, (c.dim i - (a i).val) = c.totalDim := by
  rw [ctOrder, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => Nat.add_sub_of_le (Nat.le_of_lt_succ (a i).isLt)

lemma ctOrder_le (a : c.ContactIndex) : c.ctOrder a ≤ c.totalDim :=
  Nat.le.intro (c.ctOrder_add a)

lemma contactRed_zero (w H : c.Panel → R) :
    c.contactRed w H 0 = ((∏ i, (w i)⁻¹ ^ c.dim i) / c.totalDim.factorial) * c.volume H := by
  classical
  rw [contactRed, sum_eq_single_of_mem 0 (mem_univ _)]
  · simp only [ctOrder_zero, pow_zero, one_mul, ctCoeff, add_zero, Pi.zero_apply, Fin.val_zero,
      ctPanel, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, prod_mul_distrib,
      volume]
    ring
  · intro a _ h
    rw [zero_pow (mt (c.ctOrder_eq_zero a).mp h), zero_mul]

lemma ctRed_zero_real (he : Even (∑ i, c.dim (.inl i)))
    (r : Leg → ℝ) (w : c.Panel → ℝ) (x : c.Jump → ℝ) :
    c.ctRed r w x 0 = c.kappa r w * c.lenRR r x := by
  rw [ctRed, contactRed_zero, volume_signed c he, kappa, lenRR_real,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

lemma ctPanel_scale {n a : ℕ} (h : a ≤ n) (k w H : R) :
    ctPanel n a (w / k) (H * k) = ctPanel n a w H * (k ^ n) ^ 2 := by
  have : (k ^ n) ^ 2 = k ^ (n + a) * k ^ (n - a) := by
    rw [sq, ← pow_add, ← pow_add, add_assoc, Nat.add_sub_of_le h]
  rw [ctPanel, ctPanel, this, div_eq_mul_inv, mul_inv, inv_inv, mul_pow, mul_pow]
  ring

lemma ctCoeff_scale (a : c.ContactIndex) (k w H : c.Panel → R) :
    c.ctCoeff a (w / k) (H * k) =
      c.ctCoeff a w H * (∏ i, k i ^ c.dim i) ^ 2 := by
  unfold ctCoeff
  rw [mul_assoc, ← prod_pow, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => ctPanel_scale (Nat.le_of_lt_succ (a i).isLt) ..

lemma contactRed_scale (k w H : c.Panel → R) (j : R) :
    c.contactRed (w / k) (H * k) j =
      c.contactRed w H j * (∏ i, k i ^ c.dim i) ^ 2 := by
  simp only [contactRed, ctCoeff_scale, sum_mul, mul_assoc]

lemma contact_scale (k w H : c.Panel → R) (j : R) :
    c.contact (w / k) (H * k) j =
      c.contact w H j * (∏ i, k i ^ c.dim i) ^ 2 := by
  rw [contact, contact, contactRed_scale, mul_assoc]

omit [Fintype Leg] in
lemma signed_mul (x y : c.Panel → R) :
    c.signed (x * y) = c.signed x * y := by
  funext i; cases i <;> simp

section

variable [Algebra ℝ R] (r s : Leg → ℝ) {w v : c.Panel → R} {x y : c.Jump → R} (j : R)

lemma ctRed_add_shift
    (hv : ∀ i, v i = w i / algebraMap ℝ R (Real.exp (c.extend s i)))
    (hy : ∀ j, y j = x j * algebraMap ℝ R (Real.exp (c.extend s j.1))) :
    c.ctRed (r + s) v y j = c.ctRed r w x j := by
  let k := fun i => algebraMap ℝ R (Real.exp (c.extend s i))
  have hv' : v = w / k := funext hv
  have hy' : c.span y = c.span x * k := funext (c.span_scale k hy)
  rw [ctRed, ctRed, hv', hy', signed_mul, contactRed_scale]
  simp only [k, ← map_pow, ← map_prod]
  have ne : algebraMap ℝ R (c.vol s) ≠ 0 := by simpa using (c.vol_pos s).ne'
  rw [← vol_prod_panel, vol_add, map_pow, map_pow, map_mul, mul_pow]
  rw [mul_div_mul_right _ _ (pow_ne_zero _ ne), map_pow]

lemma ctRR_add_shift
    (hv : ∀ i, v i = w i / algebraMap ℝ R (Real.exp (c.extend s i)))
    (hy : ∀ j, y j = x j * algebraMap ℝ R (Real.exp (c.extend s j.1))) :
    c.ctRR (r + s) v y j = c.ctRR r w x j := by
  rw [ctRR_factor, ctRR_factor, c.ctRed_add_shift r s j hv hy]

end

lemma ctPanel_homogeneous (n a : ℕ) (k w H : R) :
    ctPanel n a w (k * H) = k ^ (n - a) * ctPanel n a w H := by
  rw [ctPanel, ctPanel, mul_pow]; ring

lemma ctCoeff_smul (a : c.ContactIndex) (k : R) (w H : c.Panel → R) :
    c.ctCoeff a w (k • H) =
      k ^ (c.totalDim - c.ctOrder a) * c.ctCoeff a w H := by
  simp only [ctCoeff, Pi.smul_apply, smul_eq_mul, ctPanel_homogeneous, prod_mul_distrib]
  rw [prod_pow_eq_pow_sum, Nat.sub_eq_of_eq_add' (c.ctOrder_add a).symm, mul_left_comm]

lemma contactRed_smul (k : R) (w H : c.Panel → R) (j : R) :
    c.contactRed w (k • H) (k * j) = k ^ c.totalDim * c.contactRed w H j := by
  rw [contactRed, contactRed, mul_sum]
  apply sum_congr rfl; intro a _
  rw [ctCoeff_smul, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (c.ctOrder_le a)]

lemma contact_smul (k : R) (w H : c.Panel → R) (j : R) :
    c.contact w (k • H) (k * j) = k ^ (2 * c.totalDim) * c.contact w H j := by
  rw [contact, contact, contactRed_smul, mul_pow, mul_mul_mul_comm, ← pow_add, two_mul]

section

variable [Algebra ℝ R] (r : Leg → ℝ) (k : R) (w : c.Panel → R) (x : c.Jump → R) (j : R)

lemma ctRed_smul : c.ctRed r w (k • x) (k * j) = k ^ c.totalDim * c.ctRed r w x j := by
  rw [ctRed, ctRed, map_smul, map_smul, contactRed_smul, mul_div_assoc]

lemma ctRR_smul : c.ctRR r w (k • x) (k * j) = k ^ (2 * c.totalDim) * c.ctRR r w x j := by
  rw [ctRR, ctRR, map_smul, map_smul, contact_smul, mul_div_assoc]

end

section

variable {S : Type*} [Field S] (f : R →+* S)

lemma map_ctPanel (n a : ℕ) (w H : R) :
    f (ctPanel n a w H) = ctPanel n a (f w) (f H) := by simp [ctPanel]

lemma map_ctCoeff (a : c.ContactIndex) (w H : c.Panel → R) :
    f (c.ctCoeff a w H) = c.ctCoeff a (fun i => f (w i)) (fun i => f (H i)) := by
  simp [ctCoeff, map_ctPanel]

lemma map_contactRed (w H : c.Panel → R) (j : R) :
    f (c.contactRed w H j) = c.contactRed (fun i => f (w i)) (fun i => f (H i)) (f j) := by
  simp only [contactRed, map_sum, map_mul, map_pow, map_ctCoeff]

lemma map_contact (w H : c.Panel → R) (j : R) :
    f (c.contact w H j) = c.contact (fun i => f (w i)) (fun i => f (H i)) (f j) := by
  simp only [contact, map_mul, map_pow, map_contactRed]

variable [Algebra ℝ R] [Algebra ℝ S] (f : R →ₐ[ℝ] S)
variable (r : Leg → ℝ) (w : c.Panel → R) (x : c.Jump → R) (j : R)

lemma map_ctRed :
    f (c.ctRed r w x j) = c.ctRed r (fun i => f (w i)) (fun i => f (x i)) (f j) := by
  rw [ctRed, ctRed, map_div₀, map_pow, AlgHom.commutes, ← AlgHom.coe_toRingHom, map_contactRed]
  simp_rw [map_signed, map_span]

lemma map_ctRR :
    f (c.ctRR r w x j) = c.ctRR r (fun i => f (w i)) (fun i => f (x i)) (f j) := by
  rw [ctRR_factor, ctRR_factor, map_mul, map_pow, map_ctRed]

end

open Filter Topology

section

variable {K : Type*} [NormedField K] {X : Type*} {l : Filter X}
variable {w H : c.Panel → K} {ws Hs : X → c.Panel → K}
variable {j : K} {js : X → K}

lemma tendsto_ctPanel (n a : ℕ) {w H : K} {ws Hs : X → K}
    (hw : Tendsto ws l (𝓝 w)) (hH : Tendsto Hs l (𝓝 H)) (hn : w ≠ 0) :
    Tendsto (fun x => ctPanel n a (ws x) (Hs x)) l (𝓝 (ctPanel n a w H)) :=
  (((hw.inv₀ hn).pow _).mul ((hH.pow _).div_const _)).mul tendsto_const_nhds

lemma tendsto_ctCoeff (a : c.ContactIndex)
    (hw : Tendsto ws l (𝓝 w)) (hH : Tendsto Hs l (𝓝 H)) (hn : ∀ i, w i ≠ 0) :
    Tendsto (fun x => c.ctCoeff a (ws x) (Hs x)) l (𝓝 (c.ctCoeff a w H)) := by
  unfold ctCoeff
  apply tendsto_const_nhds.mul
  apply tendsto_finsetProd
  exact fun i _ => tendsto_ctPanel _ _ (tendsto_pi_nhds.mp hw i) (tendsto_pi_nhds.mp hH i) (hn i)

lemma tendsto_contactRed (hw : Tendsto ws l (𝓝 w)) (hH : Tendsto Hs l (𝓝 H))
    (hj : Tendsto js l (𝓝 j)) (hn : ∀ i, w i ≠ 0) :
    Tendsto (fun x => c.contactRed (ws x) (Hs x) (js x)) l (𝓝 (c.contactRed w H j)) := by
  unfold contactRed
  apply tendsto_finsetSum
  exact fun a _ => (hj.pow _).mul (c.tendsto_ctCoeff a hw hH hn)

lemma tendsto_contact (hw : Tendsto ws l (𝓝 w)) (hH : Tendsto Hs l (𝓝 H))
    (hj : Tendsto js l (𝓝 j)) (hn : ∀ i, w i ≠ 0) :
    Tendsto (fun x => c.contact (ws x) (Hs x) (js x)) l (𝓝 (c.contact w H j)) :=
  (hj.pow _).mul (c.tendsto_contactRed hw hH hj hn)

variable [NormedAlgebra ℝ K] {x : c.Jump → K} {xs : X → c.Jump → K}
variable {r : Leg → ℝ} {rs : X → Leg → ℝ}

lemma tendsto_ctRed (hr : Tendsto rs l (𝓝 r))
    (hw : Tendsto ws l (𝓝 w)) (hx : Tendsto xs l (𝓝 x))
    (hj : Tendsto js l (𝓝 j)) (hn : ∀ i, w i ≠ 0) :
    Tendsto (fun a => c.ctRed (rs a) (ws a) (xs a) (js a)) l (𝓝 (c.ctRed r w x j)) := by
  have hs : Tendsto (fun a => c.signed (c.span (xs a))) l (𝓝 (c.signed (c.span x))) := by
    rw [tendsto_pi_nhds] at *
    intro i; cases i
    · exact ((hx _).add (hx _)).neg
    · exact (hx _).sub (hx _)
  apply (c.tendsto_contactRed hw hs hj hn).div
  · exact (((continuous_algebraMap ℝ K).comp c.continuous_vol).tendsto r |>.comp hr).pow _
  · exact pow_ne_zero _ (by simpa using (c.vol_pos r).ne')

lemma tendsto_ctRR (hr : Tendsto rs l (𝓝 r))
    (hw : Tendsto ws l (𝓝 w)) (hx : Tendsto xs l (𝓝 x))
    (hj : Tendsto js l (𝓝 j)) (hn : ∀ i, w i ≠ 0) :
    Tendsto (fun a => c.ctRR (rs a) (ws a) (xs a) (js a)) l (𝓝 (c.ctRR r w x j)) := by
  simp only [ctRR_factor]
  exact (hj.pow _).mul (c.tendsto_ctRed hr hw hx hj hn)

end

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
