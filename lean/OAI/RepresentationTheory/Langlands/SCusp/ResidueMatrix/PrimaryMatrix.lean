module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Matrix primary calculation

Over a finite field, if a matrix Y generates an algebra with no
nontrivial idempotents, and scalar shifts of Y are all nonsingular,
then there is an integer a>1 such that any triangular block form of
any conjugate has block sizes divisible by a. We use the resulting
divisibility for total weights.

Proof: pick a monic irreducible p with det p(Y) = 0 via minimality.
p(Y) is nilpotent by the assumption on idempotents. Thus the
characteristic polynomial divides a power of p.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

namespace ResidueMatrix

open Matrix Polynomial

lemma idem_power {M : Type} [Monoid M] [Finite M] (x : M) :
    ∃ n : ℕ, n ≠ 0 ∧ x^n * x^n = x^n := by
  obtain ⟨a,b,hab,h⟩ : ∃ a b : ℕ, a < b ∧ x^a = x^b := by
    obtain ⟨a,b,hab,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun a : ℕ => x^a)
    rcases hab.lt_or_gt with ha | ha
    · exact ⟨_,_,ha,h⟩
    · exact ⟨_,_,ha,h.symm⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have hd : 0 < d := by omega
  have ht (r) : x^(a + d*r) = x^a := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.mul_succ, ← add_assoc, pow_add, ih, ← pow_add, ← h]
  let r := a+1
  obtain ⟨c,hc⟩ : ∃ c, d*r = c+a :=
    Nat.exists_eq_add_of_le' (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left r hd))
  refine ⟨d*r, (Nat.mul_pos hd (Nat.succ_pos _)).ne', ?_⟩
  nth_rw 1 [hc]
  rw [← pow_add, add_assoc, pow_add, ht, ← pow_add, ← hc]

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n]

lemma exists_singular [Nonempty n] (Y : Matrix n n k) :
    ∃ p : k[X], p.Monic ∧ Irreducible p ∧ (aeval Y p).det = 0 := by
  classical
  have hex : ∃ d, ∃ p : k[X], p.natDegree = d ∧ p.Monic ∧ (aeval Y p).det = 0 :=
    ⟨_,Y.charpoly,rfl,Y.charpoly_monic,by rw [aeval_self_charpoly, det_zero]⟩
  obtain ⟨p,hp,hm,hd⟩ := Nat.find_spec hex
  have hmin (f : k[X]) (hf : f.Monic) (hs : (aeval Y f).det = 0) :
      p.natDegree ≤ f.natDegree :=
    hp.symm ▸ Nat.find_min' hex ⟨f,rfl,hf,hs⟩
  refine ⟨p,hm,hm.irreducible_iff_natDegree.mpr ⟨?_,?_⟩,hd⟩
  · rintro rfl; simp at hd
  · intro f g hf hg he
    have : f.natDegree + g.natDegree = p.natDegree := by
      rw [← he, natDegree_mul hf.ne_zero hg.ne_zero]
    rw [← he, map_mul, det_mul] at hd
    rcases mul_eq_zero.mp hd with h | h
    · right; have := hmin _ hf h; omega
    · left; have := hmin _ hg h; omega

lemma charmatrix_factor (Y : Matrix n n k) (f : k[X]) :
    ∃ B, Matrix.scalar n f - C.mapMatrix (aeval Y f) = B * Y.charmatrix := by
  induction f using Polynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    rw [zero_mul, aeval_C, sub_eq_zero]
    ext i j : 1
    by_cases h : i = j <;> simp [h, scalar, algebraMap_eq_diagonal]
  | add f g hf hg =>
    obtain ⟨A,hA⟩ := hf
    obtain ⟨B,hB⟩ := hg
    refine ⟨A+B,?_⟩
    rw [map_add, map_add, map_add, add_mul, ← hA, ← hB]
    abel
  | monomial d a ih =>
    obtain ⟨B,hB⟩ := ih
    rw [pow_succ, ← mul_assoc]
    generalize C a * X ^ d = f at hB ⊢
    refine ⟨Matrix.scalar n X * B + C.mapMatrix (aeval Y f), ?_⟩
    rw [map_mul, map_mul, map_mul, aeval_X, add_mul, mul_assoc, ← hB,
      charmatrix, mul_sub, mul_sub]
    rw [scalar_comm (X : k[X]) (fun y => mul_comm X y), scalar_comm (X : k[X]) (fun y => mul_comm X y)]
    abel

lemma char_dvd_pow (Y : Matrix n n k) {f} (hf : aeval Y f = 0) :
    Y.charpoly ∣ f ^ Fintype.card n := by
  obtain ⟨B,hB⟩ := charmatrix_factor Y f
  rw [hf,map_zero,sub_zero] at hB
  have det_scalar : (Matrix.scalar n f).det = f ^ Fintype.card n := by simp [scalar]
  rw [← det_scalar, hB, det_mul, charpoly]
  exact dvd_mul_left _ _

lemma card_dvd {p : k[X]} (hp : Irreducible p)
    (Y : Matrix n n k) {m : ℕ} (hm : Y.charpoly ∣ p^m) :
    p.natDegree ∣ Fintype.card n := by
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow hp.prime m).mp hm
  have he : Y.charpoly.natDegree = (p^i).natDegree :=
    le_antisymm (natDegree_le_of_dvd hi.dvd (pow_ne_zero _ hp.ne_zero))
      (natDegree_le_of_dvd hi.dvd' Y.charpoly_monic.ne_zero)
  rw [← charpoly_natDegree_eq_dim Y, he, natDegree_pow]
  exact dvd_mul_left _ _

lemma weight_dvd {p : k[X]} (hp : Irreducible p)
    (Y : Matrix n n k) {m : ℕ} (hm : Y.charpoly ∣ p^m)
    {b : n → ℤ} (hb : Y.BlockTriangular b) :
    (p.natDegree : ℤ) ∣ ∑ i, b i := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ i ∈ Finset.univ, b i ∈ Finset.univ.image b from
      fun i hi => Finset.mem_image_of_mem _ hi) b]
  refine Finset.dvd_sum fun z hz => ?_
  have hd : p.natDegree ∣ Fintype.card {i | b i = z} :=
    card_dvd hp (Y.toSquareBlock b z) (dvd_trans (by
      rw [BlockTriangular.charpoly Y hb]
      exact Finset.dvd_prod_of_mem _ hz) hm)
  rw [Fintype.card_subtype] at hd
  rw [Finset.sum_congr rfl (g := fun _ => z) (fun i hi => (Finset.mem_filter.mp hi).2),
    Finset.sum_const, nsmul_eq_mul]
  exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _

/-- Bicentralizer condition. -/
def Central (Y Z : Matrix n n k) : Prop :=
  ∀ U, Commute U Y → Commute U Z

lemma central_pow (Y : Matrix n n k) (m : ℕ) : Central Y (Y^m) :=
  fun _ h => h.pow_right m

lemma central_eval (Y : Matrix n n k) (p : k[X]) : Central Y (aeval Y p) := by
  intro U h
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact (Algebra.commutes a U).symm
  | add _ _ hp hq => rw [map_add]; exact hp.add_right hq
  | monomial _ _ ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact ih.mul_right h

lemma primary_divisibility [Finite k] [Nonempty n] (Y : Matrix n n k)
    (hi : ∀ E, Central Y E → E*E=E → E=0 ∨ E=1)
    (hs : ∀ z : k, (Y + z • (1 : Matrix n n k)).det ≠ 0) :
    ∃ a : ℕ, 1 < a ∧
      ∀ (g : (Matrix n n k)ˣ) (b : n → ℤ),
        (g.val * Y * (g⁻¹).val).BlockTriangular b →
        (a : ℤ) ∣ ∑ i, b i := by
  obtain ⟨p,hp,hp',hz⟩ := exists_singular Y
  obtain ⟨m,hm,hm'⟩ := idem_power (aeval Y p)
  have hv : (aeval Y p)^m = 0 := by
    rcases hi _ (fun _ h => (central_eval Y p _ h).pow_right m) hm' with h|h
    · exact h
    · apply_fun det at h
      simp [det_pow, hz, hm] at h
  refine ⟨p.natDegree, ?_, fun g b hb => ?_⟩
  · have h := hp.natDegree_pos.mpr (hp.irreducible_iff_natDegree.mp hp').1
    by_contra hn
    rw [hp.eq_X_add_C (by omega), map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hz
    exact hs _ hz
  · refine weight_dvd hp' _ (m := m*Fintype.card n) ?_ hb
    rw [charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, pow_mul]
    exact char_dvd_pow Y (by rw [map_pow,hv])
end ResidueMatrix
end OAI.RepresentationTheory.Langlands.SCusp
