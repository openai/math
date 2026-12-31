module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Series
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Formula

/-! # Vertical integration by split relation -/

public section
noncomputable section
open Finset PowerSeries

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vol

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
variable {ι : Type*}

omit [Algebra ℝ R] in
private lemma split_root (r : R) :
    (1 - C r * X) * mk (fun a => r^a) = 1 := by
  ext a
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_mk, coeff_C_mul, coeff_one]
  cases a with
  | zero => simp
  | succ a =>
    rw [coeff_succ_X_mul, coeff_mk, pow_succ', sub_self, ite_eq_right (by omega)]

private lemma recursion (f : R →ₐ[ℝ] S) (tr : S →ₗ[ℝ] R)
    (proj : ∀ r s, tr (f r * s) = r * tr s)
    (x : S) (s : Finset ι) (r : ι → R)
    (small : ∀ i, i < s.card → tr (x^i) = 0)
    (rel : ∀ y, tr ((∏ i ∈ s, (x - f (r i))) * x * y) = 0) :
    mk (fun a => tr (x^(s.card+a))) = C (tr (x ^ s.card)) *
      ∏ i ∈ s, mk fun a => (r i)^a := by
  classical
  induction s using Finset.induction_on generalizing tr with
  | empty =>
    ext a
    rw [coeff_mk, prod_empty, mul_one, coeff_C, card_empty, Nat.zero_add]
    cases a with
    | zero => simp
    | succ a =>
      rw [pow_succ', ite_eq_right (by omega)]
      simpa using rel (x^a)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at small ⊢
    simp_rw [prod_insert hi] at rel ⊢
    let tr' := tr ∘ₗ LinearMap.mulLeft ℝ (x - f (r i))
    have eq (a : ℕ) : tr' (x^a) = tr (x^(a+1)) - r i * tr (x^a) := by
      change tr ((_ - _) * _) = _
      rw [sub_mul, map_sub, proj, pow_succ']
    specialize ih tr' (fun a b => by
        change tr (_ * _) = a * tr (_ * _)
        rw [mul_left_comm, proj])
      (fun j hj => by rw [eq, small _ (by omega), small _ (by omega), mul_zero, sub_zero])
      (fun y => by change tr (_ * _) = _; simpa only [mul_assoc] using rel y)
    rw [eq s.card, small s.card (by omega), mul_zero, sub_zero] at ih
    rw [mul_left_comm, ← ih]
    nth_rw 1 [← one_mul (PowerSeries.mk _), ← split_root (r i), mul_comm (_ - _), mul_assoc]
    congr 1
    ext a
    rw [sub_mul, one_mul, map_sub, coeff_mk, mul_assoc, coeff_C_mul, coeff_mk, eq,
      Nat.add_right_comm s.card 1 a]
    cases a with
    | zero => simp [small s.card]
    | succ a => rw [coeff_succ_X_mul, coeff_mk]; congr 4; omega

theorem vertical_eq_contact [Fintype ι] (f : R →ₐ[ℝ] S) (tr : S →ₗ[ℝ] R)
    (proj : ∀ r s, tr (f r * s) = r * tr s)
    (x : S) (p : ι → R) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (small : ∀ i, i < Fintype.card ι → tr (x^i) = 0)
    (top : tr (x^(Fintype.card ι)) = algebraMap ℝ R (∏ i, (w i)⁻¹))
    (rel : (∏ i, (x - f ((w i)⁻¹ • p i))) * x = 0)
    (deg : R →ₗ[ℝ] ℝ) (d : ℕ) (H : R) {j : ℝ} (hj : 0 ≤ j) :
    deg (tr (dp (Fintype.card ι + d) (f H + j • x))) =
      contact d deg H p w j := by
  classical
  have recu := recursion f tr proj x univ (fun i => (w i)⁻¹ • p i) small (fun y => by rw [rel, zero_mul, map_zero])
  let n (_ : ι) : ℕ := 1
  let s (i : ι) := mk fun a => p i ^ a
  rw [card_univ, top, map_prod, map_prod, ← prod_mul_distrib] at recu
  have series : mk (fun a => tr (x ^ (Fintype.card ι + a))) =
      widthSeries n w s := by
    rw [recu, widthSeries]
    refine prod_congr rfl fun i _ => ?_
    rw [show n i = 1 from rfl, pow_one]
    congr 1
    ext a
    rw [coeff_mk, coeff_rescale, Algebra.smul_def, mul_pow]
    simp only [s, coeff_mk]
  rw [cap_vertical f tr proj _ d H x small, series,
    show Fintype.card ι = ∑ i, n i by simp [n],
    seriesCap_eq_expansion, map_expansion]
  symm
  nth_rw 1 [show d = dirDim n d by simp [n, dirDim]]
  exact contact_eq_expansion n d deg H p _ (by simp [n])
    (by simp [s,n,coeff_mk]) (fun _ => Nat.one_pos) hw hj

end OAI.NumberTheory.Langlands.LatticeModifications.Vol
