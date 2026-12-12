module

public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Euler polynomials via root multiplicity

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Euler
open Polynomial

variable {k : Type*} [Field k]

structure Good (P : k[X]) : Prop where
  eval : P.eval 0 = 1
  finite : ∀ a, P.IsRoot a → IsOfFinOrder a


private lemma change_root (T : k[X] → k[X]) (hm : ∀ P Q, T (P*Q) = T P * T Q)
    (a b : k) (hr : ∀ P, (T P).IsRoot a ↔ P.IsRoot b)
    (hs : rootMultiplicity a (T (X - C b)) = 1)
    (P : k[X]) (h : P ≠ 0) (hne : T P ≠ 0) :
    rootMultiplicity a (T P) = rootMultiplicity b P := by
  induction n : rootMultiplicity b P generalizing P with
  | zero =>
    apply rootMultiplicity_eq_zero
    rw [hr]
    rw [← rootMultiplicity_pos h, n]; exact lt_irrefl _
  | succ n ih =>
    classical
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr ((rootMultiplicity_pos h).mp (by show 0 < rootMultiplicity b P; omega))
    rw [rootMultiplicity_mul h, rootMultiplicity_X_sub_C,ite_eq_left rfl] at n
    rw [hm] at hne ⊢
    rw [rootMultiplicity_mul hne, hs, ih Q (right_ne_zero_of_mul h)
      (right_ne_zero_of_mul hne) (by omega)]
    omega

lemma rootMultiplicity_reverse (P : k[X]) (h : P ≠ 0) (a : k) (ha : a ≠ 0) :
    rootMultiplicity a P.reverse = rootMultiplicity a⁻¹ P := by
  have hr (Q : k[X]) : Q.reverse.IsRoot a ↔ Q.IsRoot a⁻¹ := by
    let := invertibleOfNonzero (inv_ne_zero ha)
    have := eval₂_reverse_eq_zero_iff (RingHom.id k) a⁻¹ Q
    rw [invOf_eq_inv, inv_inv] at this
    exact this
  refine change_root _ reverse_mul_of_domain a _ hr ?_ _ h (reverse_eq_zero.not.mpr h)
  have h' := reverse_eq_zero.not.mpr (X_sub_C_ne_zero a⁻¹)
  apply le_antisymm
  · have he := natDegree_le_of_dvd (pow_rootMultiplicity_dvd _ a) h'
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at he
    exact he.trans ((reverse_natDegree_le _).trans (by rw [natDegree_X_sub_C]))
  · exact (rootMultiplicity_pos h').mpr ((hr _).mpr (by simp))


namespace Good

variable {P Q : k[X]}

lemma ne (h : Good P) : P ≠ 0 := fun e => one_ne_zero (by rw [← h.eval,e,eval_zero])

lemma one : Good (1 : k[X]) where
  eval := eval_one
  finite a ha := by simp at ha

lemma mul (h : Good P) (h' : Good Q) : Good (P * Q) where
  eval := by rw [eval_mul,h.eval,h'.eval,one_mul]
  finite a ha := by
    have : P.IsRoot a ∨ Q.IsRoot a := by simpa using ha
    exact this.elim (h.finite a) (h'.finite a)

lemma comp (h : Good P) {n : ℕ} (hn : 0 < n) : Good (P.comp (X ^ n)) where
  eval := by rw [eval_comp,eval_pow,eval_X,zero_pow hn.ne',h.eval]
  finite a ha := by
    rw [IsRoot,eval_comp,eval_pow,eval_X] at ha
    exact (h.finite _ ha).of_pow hn.ne'

lemma mult_comp [CharZero k] (h : Good P) {n : ℕ} (hn : 0 < n)
    (a : k) (ha : a ≠ 0) :
    rootMultiplicity a (P.comp (X ^ n)) = rootMultiplicity (a ^ n) P := by
  refine change_root (·.comp (X ^ n)) (fun P Q => mul_comp ..) a _
    (fun P => by simp [IsRoot]) ?_ P h.ne (h.comp hn).ne
  rw [sub_comp,X_comp,C_comp]
  have he := X_pow_sub_C_ne_zero hn (a ^ n)
  refine le_antisymm (not_lt.mp ?_) ((rootMultiplicity_pos he).mpr (by simp))
  rw [one_lt_rootMultiplicity_iff_isRoot he]
  rw [derivative_sub, derivative_X_pow, derivative_C]
  simp [IsRoot,ha,hn.ne']


variable {ι : Type*}

lemma finset {s : Finset ι} {f : ι → k[X]} (h : ∀ i ∈ s, Good (f i)) :
    Good (∏ i ∈ s, f i) :=
  Finset.prod_induction _ Good (fun _ _ => mul) one h

lemma mult_finset {s : Finset ι} {f : ι → k[X]} (h : ∀ i ∈ s, Good (f i)) (a : k) :
    rootMultiplicity a (∏ i ∈ s, f i) = ∑ i ∈ s, rootMultiplicity a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self ..)
    have hs : ∀ i ∈ s, Good (f i) := fun _ hm => h _ (Finset.mem_insert_of_mem hm)
    rw [Finset.prod_insert hi, rootMultiplicity_mul (hi'.mul (finset hs)).ne, ih hs, Finset.sum_insert hi]

lemma finite_of_mem_roots (h : Good P) {a} (ha : a ∈ P.roots) : IsOfFinOrder a :=
  h.finite _ ((mem_roots h.ne).mp ha)

variable [IsAlgClosed k]

lemma factor (h : Good P) :
    P = (P.roots.map (fun a => 1 - C a⁻¹ * X)).prod := by
  let R := (P.roots.map (fun a => 1 - C a⁻¹ * X)).prod
  let c := P.leadingCoeff * (P.roots.map (fun a => -a)).prod
  have hf : P = C c * R := by
    refine (IsAlgClosed.splits P).eq_prod_roots.trans ?_
    rw [map_mul, mul_assoc, map_multiset_prod,Multiset.map_map]
    unfold R
    rw [← Multiset.prod_map_mul]
    refine congrArg (fun s => C P.leadingCoeff * Multiset.prod s)
      (Multiset.map_congr rfl fun a ha => ?_)
    rw [Function.comp_apply,map_neg,neg_mul,mul_sub,mul_one, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (h.finite_of_mem_roots ha).isUnit.ne_zero, map_one,one_mul, neg_sub]
  have hc : c = 1 := by
    have e : R.eval 0 = 1 := by simp [R,eval_multiset_prod]
    have := h.eval
    rwa [hf,eval_mul,eval_C,e,mul_one] at this
  exact hf.trans (by rw [hc,map_one,one_mul])

lemma ext (h : Good P) (h' : Good Q)
    (e : ∀ a : k, IsOfFinOrder a → rootMultiplicity a P = rootMultiplicity a Q) : P = Q := by
  classical
  have he : P.roots = Q.roots := by
    refine Multiset.ext.mpr fun a => ?_
    rw [count_roots,count_roots]
    by_cases ha : IsOfFinOrder a
    · exact e a ha
    · rw [rootMultiplicity_eq_zero (mt (h.finite a) ha),rootMultiplicity_eq_zero (mt (h'.finite a) ha)]
  rw [h.factor,h'.factor,he]

end Good

open Module End
variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [CharZero k] (T : Module.End k V)

lemma mult_reverse_charpoly (h : IsOfFinOrder T) (a : k) (ha : a ≠ 0) :
    rootMultiplicity a T.charpoly.reverse = finrank k (T.eigenspace a⁻¹) := by
  have hs : (X ^ orderOf T - 1 : k[X]).Separable :=
    X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr h.orderOf_pos.ne')
  have ht : T.IsSemisimple :=
    isSemisimple_of_squarefree_aeval_eq_zero hs.squarefree (by simp)
  rw [rootMultiplicity_reverse T.charpoly T.charpoly_monic.ne_zero a ha,
    ← LinearMap.finrank_maxGenEigenspace_eq,
    (isFinitelySemisimple_iff_isSemisimple.mpr ht).maxGenEigenspace_eq_eigenspace]


lemma good_reverse_charpoly (h : IsOfFinOrder T) : Good T.charpoly.reverse := by
  have he : T.charpoly.reverse.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact T.charpoly_monic
  refine ⟨he,?_⟩
  intro a ha
  have hz : a ≠ 0 := by rintro rfl; exact one_ne_zero (he.symm.trans ha)
  have hm := (rootMultiplicity_pos (reverse_eq_zero.not.mpr T.charpoly_monic.ne_zero)).mpr ha
  rw [mult_reverse_charpoly T h a hz, Module.finrank_pos_iff] at hm
  obtain ⟨x,hx⟩ := exists_ne (0 : T.eigenspace a⁻¹)
  have hp (n : ℕ) : (T^n) x.val = (a⁻¹^n) • x.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply,ih,map_smul,mem_eigenspace_iff.mp x.prop,pow_succ,smul_smul]
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf T,h.orderOf_pos,?_⟩
  rw [← inv_eq_one, ← inv_pow]
  exact smul_left_injective k (Subtype.coe_ne_coe.mpr hx) (by
    dsimp only
    rw [one_smul, ← hp,pow_orderOf_eq_one]; rfl)

end Artin.Euler

end OAI.NumberTheory.Transcendence
