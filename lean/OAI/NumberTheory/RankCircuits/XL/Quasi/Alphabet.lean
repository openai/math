module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Trace
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Root-of-unity relations with finite alphabets
-/


noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


namespace Alphabet

private abbrev A := ↥(algebraicClosure ℚ ℂ)

private def zeta (n : ℕ) (hn : n ≠ 0) : A :=
  ⟨root n, IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
    (by rw [(primitive_root hn).pow_eq_one]; exact isIntegral_one)⟩

private lemma primitive (n : ℕ) (hn : n ≠ 0) : IsPrimitiveRoot (zeta n hn) n :=
  IsPrimitiveRoot.of_map_of_injective (f := (algebraicClosure ℚ ℂ).val)
    (primitive_root hn) Subtype.val_injective

private def Fix (N : ℕ) (σ : A ≃ₐ[ℚ] A) : Prop :=
  ∀ z, z^N = 1 → σ z = z

private lemma action (N l j : ℕ) (hn : N ≠ 0) (hl : l ≠ 0)
    (hc : N.Coprime l) (hj : j.Coprime l) :
    ∃ σ : A ≃ₐ[ℚ] A, Fix N σ ∧ ∀ z, z^l = 1 → σ z = z^j := by
  obtain ⟨k,kn,kl⟩ := Nat.chineseRemainder hc 1 j
  have ck : k.Coprime (N*l) := Nat.Coprime.mul_right
    (kn.gcd_eq.trans (by simp)) (kl.gcd_eq.trans hj)
  let n := N*l
  have : NeZero n := ⟨mul_ne_zero hn hl⟩
  let x := zeta n (NeZero.ne n)
  have p : IsPrimitiveRoot x n := primitive n _
  have conj : IsConjRoot ℚ (x^k) x :=
    (Polynomial.cyclotomic_eq_minpoly_rat (p.pow_of_coprime k ck) (NeZero.pos n)).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos n))
  have : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
  have := IsAlgClosure.normal ℚ A
  obtain ⟨σ,e⟩ := conj.exists_algEquiv
  have all (m r : ℕ) (h : m ∣ n) (kr : k ≡ r [MOD m]) (z : A) (hz : z^m = 1) :
      σ z = z^r := by
    have zz : z^n = 1 := by obtain ⟨u,e⟩ := h; rw [e,pow_mul,hz,one_pow]
    have zk : σ z = z^k := by
      obtain ⟨a,_,rfl⟩ := p.eq_pow_of_pow_eq_one zz
      rw [map_pow,e,pow_right_comm]
    have mod (a : ℕ) : z^a = z^(a%m) := by
      conv_lhs => rw [← Nat.mod_add_div a m,pow_add,pow_mul,hz,one_pow,mul_one]
    exact zk.trans ((mod k).trans ((congrArg (fun b => z^b) kr).trans (mod r).symm))
  exact ⟨σ,fun z h => (all _ _ (dvd_mul_right ..) kn z h).trans (pow_one _),
    all _ _ (dvd_mul_left ..) kl⟩

variable {α : Type}

private def span (L : (α → A) →ₗ[A] ℂ) (N : ℕ) : Submodule A (α → A) :=
  Submodule.span A {x | L x = 0 ∧ ∀ σ, Fix N σ → σ ∘ x = x}

private lemma span_mono (L : (α → A) →ₗ[A] ℂ) {n m : ℕ} (h : n ∣ m) :
    span L n ≤ span L m :=
  Submodule.span_mono (fun _ ⟨e,k⟩ => ⟨e, fun σ hs => k σ (fun z hz => hs z (by
    obtain ⟨r,rfl⟩ := h
    rw [pow_mul,hz,one_pow]))⟩)

private lemma span_eval {L : (α → A) →ₗ[A] ℂ} {N σ} (hs : Fix N σ) {x} (hx : x ∈ span L N) :
    L (σ ∘ x) = 0 := by
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem x hx => rw [hx.2 _ hs]; exact hx.1
  | zero => rw [show σ ∘ (0 : α → A) = 0 from funext fun _ => map_zero _, map_zero]
  | add x y _ _ hx hy =>
    rw [show σ ∘ (x+y) = σ ∘ x + σ ∘ y from funext fun _ => map_add ..,
      map_add,hx,hy,add_zero]
  | smul a x _ hx =>
    rw [show σ ∘ (a • x) = σ a • (σ ∘ x) from funext fun _ => map_mul ..,
      map_smul,hx,smul_zero]

variable [Fintype α]

private lemma stable (L : (α → A) →ₗ[A] ℂ) :
    ∃ N, N ≠ 0 ∧ ∀ l, l ≠ 0 → span L l ≤ span L N := by
  let s := span L '' {n | n ≠ 0}
  obtain ⟨_,⟨N,hN,rfl⟩,max⟩ := wellFounded_gt.has_min s ⟨_,1,one_ne_zero,rfl⟩
  refine ⟨N,hN,fun l hl => ?_⟩
  have e := (span_mono L (dvd_mul_right N l)).eq_of_not_lt
    (max _ ⟨N*l,mul_ne_zero hN hl,rfl⟩)
  rw [e]
  exact span_mono L (dvd_mul_left ..)

private lemma rotate (c : α → ℂ) :
    ∃ N, ∀ l, l.Prime → N < l →
      ∀ (v : ℕ → α) (z : A), z^l = 1 →
      (∑ i ∈ Finset.range l, (z:ℂ)^i * c (v i)) = 0 →
      ∀ j, j.Coprime l → (∑ i ∈ Finset.range l, ((z:ℂ)^j)^i * c (v i)) = 0 := by
  classical
  let L : (α → A) →ₗ[A] ℂ := ∑ i, (LinearMap.proj i).smulRight (c i)
  obtain ⟨N,hN,stable⟩ := stable L
  refine ⟨N,fun l hl lt v z hz h j hj => ?_⟩
  have hc : l.Coprime N := hl.coprime_iff_not_dvd.mpr
    (fun d => lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) d))
  obtain ⟨σ,hs,k⟩ := action N l j hN hl.ne_zero hc.symm hj
  let x (r : A) := ∑ i ∈ Finset.range l, (Pi.single (v i) (r^i) : α → A)
  have act (τ : A ≃ₐ[ℚ] A) : τ ∘ x z = x (τ z) := by
    funext a
    simp [x, Finset.sum_apply, Pi.single_apply, apply_ite τ]
  have eval (r : A) : L (x r) = ∑ i ∈ Finset.range l, (r:ℂ)^i * c (v i) := by
    unfold x; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [L,LinearMap.sum_apply,Pi.single_apply,ite_smul]
    rfl
  have mem : x z ∈ span L l :=
    Submodule.subset_span ⟨(eval z).trans h,fun τ ht => by rw [act,ht z hz]⟩
  have zero := span_eval hs (stable l hl.ne_zero mem)
  rw [act,k z hz,eval] at zero
  exact zero

private lemma recover (a : ℕ → ℂ) {l : ℕ} (hl : l.Prime) {z : ℂ} (hz : IsPrimitiveRoot z l)
    (h : ∀ j, j.Coprime l → (∑ i ∈ Finset.range l, (z^j)^i * a i) = 0)
    (k : ℕ) (hk : k < l) :
    ∑ i ∈ Finset.range l, a i = l * a k := by
  let s := Finset.range l
  calc
    _ = ∑ j ∈ s, (z^k)⁻¹ ^ j * (∑ i ∈ s, (z^j)^i * a i) := by
      symm
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hl.pos)]
      · simp [s]
      · intro j hj ne
        rw [h, mul_zero]
        exact (hl.coprime_iff_not_dvd.mpr (fun d =>
          (Finset.mem_range.mp hj).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) d))).symm
    _ = ∑ i ∈ s, (∑ j ∈ s, (z^i / z^k)^j) * a i := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [div_eq_inv_mul,mul_pow,mul_assoc,pow_right_comm z j i]
    _ = _ := by
      have nz := pow_ne_zero k (hz.ne_zero hl.ne_zero)
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
      · simp [s, nz]
      · intro i hi ne
        rw [geom_sum_eq,div_pow,pow_right_comm z i l,pow_right_comm z k l,hz.pow_eq_one]
        · simp
        · exact fun e => ne (hz.pow_inj (Finset.mem_range.mp hi) hk ((div_eq_one_iff_eq nz).mp e))

public theorem rigid (c : α → ℂ) :
    ∃ N, ∀ l, l.Prime → N < l →
      ∀ z : ℂ, IsPrimitiveRoot z l →
      ∀ v : ℕ → α, (∑ i ∈ Finset.range l, z^i * c (v i)) = 0 →
      ∀ i < l, c (v i) = c (v 0) := by
  obtain ⟨N,p⟩ := rotate c
  refine ⟨N,fun l hl b z hz v h i hi => ?_⟩
  let r : A := ⟨z,IsIntegral.of_pow hl.pos (by rw [hz.pow_eq_one]; exact isIntegral_one)⟩
  have eq := recover (fun j => c (v j)) hl hz (p l hl b v r (Subtype.ext hz.pow_eq_one) h)
  exact mul_left_cancel₀ (show (l:ℂ) ≠ 0 by exact_mod_cast hl.ne_zero)
    ((eq i hi).symm.trans (eq 0 hl.pos))

end Alphabet
end OAI.NumberTheory.RankCircuits.XL.Quasi
