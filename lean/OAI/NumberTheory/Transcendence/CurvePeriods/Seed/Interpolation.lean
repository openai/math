module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Pascal
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Interpolation at the diagonal

Integers on the diagonal of an m-box, with rectangular jets.
With well-separated side lengths D_i, p^m such points will see every
polynomial in the box already at depths only slightly above D_i/p.

This supplies the separation/spanning step in P6 §i9 without an
intersection estimate. We work at an auxiliary small prime p. Reading
one base-p digit at a time, we can distinguish the polynomial in the
first variable mod p from jets at the p residues. The slop in depth
there gives enough p-adic precision to run recursively in the other
variables.

The application is to characteristic zero: `Diagonal.interpolate`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

namespace Diagonal

/-! ## Univariate via all residues -/

section
open Polynomial

private theorem finite_jets {F : Type} [Field F] [Fintype F] (f : F[X])
    (b : ℕ) (small : f.natDegree < Fintype.card F * b)
    (h : ∀ x : F, ∀ j < b, (taylor x f).coeff j = 0) :
    f = 0 := by
  have dvd (x : F) : (X - C x)^b ∣ f := by
    have := map_dvd (taylorAlgHom (-x)) (X_pow_dvd_iff.mpr (h x))
    simpa [taylor_taylor, sub_eq_add_neg] using this
  have prod : (∏ x : F, (X-C x)^b) ∣ f := by
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ?_) (fun x _ => dvd x)
    exact (pairwise_coprime_X_sub_C Function.injective_id hxy).pow
  by_contra hne
  have large := natDegree_le_of_dvd prod hne
  rw [natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow b)] at large
  apply small.not_ge
  simpa [natDegree_pow] using large

private theorem digits {p d b : ℕ} (hp : p.Prime) (hd : d ≤ p*b)
    (f : Fin d → ℤ)
    (h : ∀ r : ℕ, r < p → ∀ j < b,
      (p : ℤ) ∣ ∑ i, pascal (r : ℤ) j i.val * f i)
    (i : Fin d) : (p : ℤ) ∣ f i := by
  have : Fact p.Prime := ⟨hp⟩
  let c := Int.castRingHom (ZMod p)
  let g := polyOfCoeffs (c ∘ f)
  have hg : g.natDegree < d := polyOfCoeffs_natDegree _ (by have := i.isLt; omega)
  have eq : g = 0 := by
    apply finite_jets g b
    · rw [ZMod.card]
      exact hg.trans_le hd
    intro x j hj
    have hw : c (∑ i, pascal (x.val : ℤ) j i.val * f i) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (h x.val x.val_lt j hj)
    simp only [map_sum, map_mul, map_pascal, map_natCast, ZMod.natCast_zmod_val] at hw
    rw [pascal_apply _ _ _ hg]
    simpa only [g, polyOfCoeffs_coeff, Function.comp_apply] using hw
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  have hc : g.coeff i = c (f i) := polyOfCoeffs_coeff (c ∘ f) i
  rw [eq, coeff_zero] at hc
  exact hc.symm
end

/-!
## Recursive argument

We prove a quantitative form of injectivity over ℤ (`Bound`). From high
divisibility of the data for a box polynomial f, we must recover at
least one digit (mod p); repeating gives the estimate.

By univariate interpolation mod p on the first variable, it suffices
to detect mod p a slice (a jet in that variable alone at an integer
residue r). For t ≡ r mod p, shift first-coordinate jets from t back
to r; although we do not have the whole derivative list, we have
enough slack to approximate p-adically, and now the slice's
remaining-coordinate jets at these centers t are highly divisible.

On the renormalized box with first variable omitted and translated
and scaled remaining variables, t is a good full set of centers
again, so induction supplies the claim for the slice.
-/
variable {p m : ℕ}

section
variable {D : Fin (m+1) → ℕ}

/-- Jet in the first variable only. -/
private def sliceAt (r : ℤ) (d : ℕ) (f : Monos D → ℤ)
    (a : Monos (fun i => D (Fin.succ i))) : ℤ :=
  ∑ i : Fin (D 0), pascal r d i.val * f (Fin.cons i a)

private theorem jet_sliceAt (r t : ℤ) (d : ℕ) (j : Fin m → ℕ)
    (f : Monos D → ℤ) :
    boxJet (fun _ => t) j (sliceAt r d f) =
      ∑ e : Fin (D 0), pascal (r-t) d e.val *
        boxJet (fun _ => t) (Fin.cons e.val j) f := by
  simp only [boxJet, sliceAt, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm,
      ← (Fin.consEquiv (fun i => Fin (D i))).sum_comp,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show pascal r d i.val = _ from
      (congrArg (fun x => pascal x d i.val) (sub_add_cancel r t).symm).trans
        (pascal_add _ _ d i),
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [jetRow, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  ring!
end

variable {D J : Fin m → ℕ}

private def vanish (p : ℕ) (J : Fin m → ℕ) {D : Fin m → ℕ}
    (f : Monos D → ℤ) (n : ℕ) : Prop :=
  ∀ t : ℕ, t < p^m → ∀ j, (∀ i, j i < J i) →
    (p : ℤ)^n ∣ boxJet (fun _ => t) j f

/-- Crude precision loss budget. -/
private def Bound (p : ℕ) (D J : Fin m → ℕ) : Prop :=
  ∀ n (f : Monos D → ℤ), vanish p J f ((∑ i, D i) + n) →
    ∀ a, (p : ℤ)^n ∣ f a

/-- It suffices to detect the input modulo p. -/
private theorem bound_of_one (hp : p.Prime)
    (h : ∀ f : Monos D → ℤ, vanish p J f ((∑ i, D i) + 1) → ∀ a, (p : ℤ) ∣ f a) :
    Bound p D J := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f hf a
    have hf1 : vanish p J f ((∑ i, D i)+1) :=
      fun t ht j hj => dvd_trans (pow_dvd_pow _ (by omega)) (hf t ht j hj)
    choose g hg using h f hf1
    rw [pow_succ', hg a, mul_dvd_mul_iff_left p0]
    refine ih g ?_ a
    intro t ht j hj
    specialize hf t ht j hj
    have lin : boxJet (fun _ => (t : ℤ)) j f = p * boxJet (fun _ => (t : ℤ)) j g := by
      unfold boxJet
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hg, mul_left_comm]
    rwa [lin, ← Nat.add_assoc, pow_succ', mul_dvd_mul_iff_left p0] at hf

/-- From the bound, work on a residue class of centers by rescaling. -/
private theorem Bound.on_residue (hp : p.Prime) (h : Bound p D J)
    (r : ℤ) (f : Monos D → ℤ)
    (hf : ∀ u : ℕ, u < p^m → ∀ j, (∀ i, j i < J i) →
      (p : ℤ)^(2*(∑ i, D i)+1) ∣ boxJet (fun _ => (p : ℤ)*u + r) j f)
    (a : Monos D) : (p : ℤ) ∣ f a := by
  let g (b : Monos D) :=
    (p : ℤ)^(∑ i, inds b i) * boxJet (fun _ => r) (inds b) f
  have vg : vanish p J g ((∑ i, D i) + ((∑ i, D i)+1)) := by
    intro u hu j hj
    unfold g
    rw [boxJet_scale, ← boxJet_add, ← Nat.add_assoc, ← two_mul]
    exact dvd_mul_of_dvd_right (hf u hu j hj) _
  have v (b : Monos D) : (p : ℤ) ∣ boxJet (fun _ => r) (inds b) f := by
    have le : (∑ i, inds b i) ≤ ∑ i, D i :=
      Finset.sum_le_sum fun i _ => (b i).isLt.le
    have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply (mul_dvd_mul_iff_left (pow_ne_zero (∑ i, inds b i) p0)).mp
    rw [← pow_succ]
    exact dvd_trans (pow_dvd_pow _ (Nat.succ_le_succ le)) (h _ _ vg b)
  rw [← boxJet_zero a f, ← neg_add_cancel (fun _ => r), boxJet_add]
  exact Finset.dvd_sum fun b _ => dvd_mul_of_dvd_right (v b) _

/-- Separate lengths: after depth b in this coordinate,
we have room for the precision loss when scaling the others. -/
def Room (p : ℕ) (D J : Fin m → ℕ) : Prop :=
  ∀ i, ∃ b : ℕ, D i ≤ p*b ∧
    b + 2 * (∑ j, if i < j then D j else 0) ≤ min (J i) (D i)

private theorem Room.tail {D J : Fin (m+1) → ℕ}
    (h : Room p D J) :
    Room p (fun i => D i.succ) (fun i => J i.succ) := by
  intro i
  simpa [Fin.sum_univ_succ] using h i.succ

private theorem bound (hp : p.Prime) (room : Room p D J) : Bound p D J := by
  induction m with
  | zero =>
    intro n f hf a
    have h := hf 0 (by simp) (inds a) (by intro i; exact Fin.elim0 i)
    simpa only [Nat.cast_zero, ← Pi.zero_def, boxJet_zero, Finset.univ_eq_empty,
      Finset.sum_empty, zero_add] using h
  | succ m ih =>
    obtain ⟨b, cover, loss⟩ := room 0
    simp [Fin.sum_univ_succ] at loss
    apply bound_of_one hp
    intro f hf a
    obtain ⟨⟨i,a'⟩, rfl⟩ := (Fin.consEquiv (fun k => Fin (D k))).surjective a
    refine digits hp cover (fun x => f (Fin.cons x a')) ?_ i
    intro r hr d hd
    change (p : ℤ) ∣ sliceAt r d f a'
    apply (ih room.tail).on_residue hp r
    intro u hu j hj
    rw [jet_sliceAt]
    apply Finset.dvd_sum
    intro e _
    by_cases low : e.val < J 0
    · -- Low jets known at the nearby center.
      have ht : p*u+r < p^(m+1) := calc
        _ < p*u+p := Nat.add_lt_add_left hr _
        _ ≤ _ := by rw [← Nat.mul_succ, pow_succ']; exact Nat.mul_le_mul_left _ hu
      have ok : ∀ k : Fin (m+1), Fin.cons (α := fun _ => ℕ) e.val j k < J k := by
        intro k
        cases k using Fin.cases with
        | zero => simpa using low
        | succ k => simpa using hj k
      have near := hf _ ht _ ok
      rw [Nat.cast_add, Nat.cast_mul, Fin.sum_univ_succ] at near
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega)) near) _
    · -- For high ones we can afford the shift error.
      refine dvd_mul_of_dvd_left ?_ _
      rw [pascal, show (r:ℤ)-(p*u+r) = p*(-(u:ℤ)) by ring, mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

end Diagonal

/-! ## Interpolation over ℂ -/
section
variable {I S R : Type} [Fintype I] (D J : I → ℕ)

def jetMatrix [CommSemiring R] (center : S → I → R) :
    Matrix (S × Monos J) (Monos D) R :=
  Matrix.of fun w => jetRow (center w.1) (inds w.2)

variable [DecidableEq I]

def Reads (center : S → I → ℂ) : Prop :=
  Function.Injective (jetMatrix D J center).mulVec

theorem Reads.decoder [Fintype S] {D J : I → ℕ} {center : S → I → ℂ}
    (h : Reads D J center) :
    ∃ dec : Monos D → S × Monos J → ℂ, ∀ a b : Monos D,
      ∑ w, dec a w * jetRow (center w.1) (inds w.2) b = if a = b then 1 else 0 := by
  classical
  let A := jetMatrix D J center
  have hinj : Function.Injective (Matrix.toLin' A) := h
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let B := LinearMap.toMatrix' g
  have he : B * A = 1 := by
    apply Matrix.toLin'.injective
    simpa [Matrix.toLin'_mul, B]
  exact ⟨fun a w => B a w, fun a b => by
    simpa [Matrix.mul_apply, A, jetMatrix, Matrix.one_apply]
      using congrArg (fun M => M a b) he⟩

end

namespace Diagonal

variable {p m : ℕ} {D J : Fin m → ℕ}

private theorem diagonal (hp : p.Prime) (room : Room p D J) :
    Reads D J (fun (t : Fin (p^m)) _ => (t.val : ℂ)) := by
  let A := jetMatrix D J (fun (t : Fin (p^m)) _ => (t.val : ℤ))
  have int : Function.Injective A.mulVec := by
    apply (injective_iff_map_eq_zero A.mulVecLin).mpr
    intro f hf
    funext a
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (f a).natAbs hp.one_lt
    have dvd : (p : ℤ)^n ∣ f a := by
      refine bound hp room n f ?_ a
      intro t ht j hj
      rw [show boxJet (fun _ => (t : ℤ)) j f = 0 from
        congrFun hf (⟨t, ht⟩, fun i => ⟨j i, hj i⟩)]
      exact dvd_zero _
    change f a = 0
    by_contra he
    exact hn.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero dvd he)
  rw [Reads, Matrix.mulVec_injective_iff]
  rw [Matrix.mulVec_injective_iff] at int
  convert linearIndependent_algebraMap_comp_iff (S := ℂ) |>.mpr int using 1
  ext a ⟨t,j⟩
  simp only [A, jetMatrix, Matrix.col_apply, Matrix.of_apply, Function.comp_apply, map_jetRow]
  simp [Function.comp_def]

/-- If the centers include the first p^m naturals on the diagonal, then
jets determine every polynomial in the box, given separation and depth. -/
theorem interpolate (hp : p.Prime) (room : Room p D J)
    {S : Type} (center : S → Fin m → ℂ)
    (hc : ∀ t : ℕ, t < p^m → ∃ s, center s = fun _ => (t : ℂ)) :
    Reads D J center := by
  intro f g he
  apply diagonal hp room
  funext w
  obtain ⟨s, hs⟩ := hc w.1.val w.1.isLt
  have hs' : boxJet (center s) (inds w.2) f = boxJet (center s) (inds w.2) g :=
    congrFun he (s, w.2)
  rw [hs] at hs'
  exact hs'

end Diagonal

theorem isOpen_reads {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (D J : I → ℕ) :
    IsOpen {center : S → I → ℂ | Reads D J center} := by
  simp only [Reads, Matrix.mulVec_injective_iff]
  have cont : Continuous (fun center : S → I → ℂ => (jetMatrix D J center).col) := by
    refine continuous_pi fun a => continuous_pi fun w => ?_
    simp only [Matrix.col_apply, jetMatrix, Matrix.of_apply, jetRow, pascal]
    fun_prop
  have h : IsOpen {f : Monos D → (S × Monos J → ℂ) | LinearIndependent ℂ f} :=
    isOpen_setOfPred_linearIndependent
  exact h.preimage cont

section

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {D J : I → ℕ}
  {center : S → I → ℂ}

theorem Reads.row (h : Reads D J center) (f : Monos D → ℂ) :
    ∃ c : S × Monos J → ℂ, ∀ b : Monos D,
      ∑ w, c w * jetRow (center w.1) (inds w.2) b = f b := by
  obtain ⟨dec, hd⟩ := h.decoder
  refine ⟨fun w => ∑ a, f a * dec a w, fun b => ?_⟩
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hd]
  simp

/-- Express any translated differential operator of specified orders
using the list of centers & jets that interpolates. -/
theorem Reads.expand_op (h : Reads D J center) (x : I → ℂ) (a : I → ℕ) :
    ∃ c : S × Monos J → ℂ, ∀ (b k : I → ℕ) (u : Monos D),
      ∏ i, op (x i) (a i) (b i) (k i) (u i).val =
      ∑ w, c w * ∏ i, op (center w.1 i) (w.2 i).val (b i) (k i) (u i).val := by
  obtain ⟨c,hc⟩ := h.row (jetRow x a)
  refine ⟨c, fun b k u => ?_⟩
  let v : Monos D := fun i =>
    ⟨(u i).val - (k i - b i), lt_of_le_of_lt (Nat.sub_le ..) (u i).isLt⟩
  simp only [op_flat, Finset.prod_mul_distrib]
  change _ * jetRow x a v = _
  rw [← hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
