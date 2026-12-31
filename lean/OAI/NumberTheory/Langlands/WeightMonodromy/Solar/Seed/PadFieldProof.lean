module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.PadField
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Seed.Pod
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Uniform residue slot for the sums

The roots of an m-fold Frobenius-fixed polynomial give uniform
residues. The set of these residues is fixed by the prime/place, independent
of the chosen embedding, so the Slot size works simultaneously.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Seed

open Polynomial _root_.NumberField IsLocalRing
open scoped Classical

section

variable {F B : Type} [Field F] [Fintype B]

private lemma linear_count (z : B → F) (a : F) :
    Nat.card {b // z b = a} = rootMultiplicity a (∏ b, (X - C (z b))) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  induction Finset.univ (α:=B) using Finset.induction_on with
  | empty => symm; simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.prod_insert hb, ih, rootMultiplicity_mul,
      rootMultiplicity_X_sub_C]
    · simp only [eq_comm]
    exact mul_ne_zero (X_sub_C_ne_zero _) <|
      Finset.prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _)

private lemma multiple_count {p : F[X]} (hp : p.Separable) {a} (ha : p.IsRoot a) (m : ℕ) :
    rootMultiplicity a (p^m) = m := by
  have h : rootMultiplicity a p = 1 :=
    Nat.le_antisymm (rootMultiplicity_le_one_of_separable hp _) ((rootMultiplicity_pos hp.ne_zero).mpr ha)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, rootMultiplicity_mul, ih, h]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero


private lemma field {k : Type} [Field k] [Finite k] (j : k →+* F)
    {n : ℕ} (hn : n ≠ 0) (Q : ℕ) (hQ : Q = Nat.card k ^ n) :
    (X^Q - X : F[X]).Separable ∧
    ∃ K : Subfield F, (∀ a : F, a ∈ K ↔ a^Q = a) ∧ ∀ b : k, j b ∈ K := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hQ
  obtain ⟨p,hp,r,pp,hr⟩ := FiniteField.card' k
  let : Fact p.Prime := ⟨pp⟩
  let := charP_of_injective_ringHom j.injective p
  let l : ℕ := r.val * n
  have q : Q = p^l := by simp [l, pow_mul, hQ, hr]
  refine ⟨galois_poly_separable p _ ?_, ?_⟩
  · rw [q]
    exact dvd_pow_self _ (mul_ne_zero r.pos.ne' hn)
  let K := (iterateFrobenius F p l).eqLocusField (RingHom.id F)
  have mem (a : F) : a ∈ K ↔ a^Q = a := by rw [q]; rfl
  exact ⟨K, mem, fun b => (mem _).mpr (by rw [hQ, ← map_pow, FiniteField.pow_card_pow])⟩

private lemma uniform {z : B → F} {Q m : ℕ} (hm : m ≠ 0)
    (K : Subfield F) (mem : ∀ x : F, x ∈ K ↔ x^Q = x)
    (sep : (X^Q-X : F[X]).Separable)
    (prod : ∏ b, (X-C (z b)) = (X^Q-X)^m) :
    Finite K ∧ (∀ b, z b ∈ K) ∧ (∀ a ∈ K, Nat.card {b // z b = a} = m) := by
  have root (a : F) : IsRoot (X^Q-X) a ↔ a ∈ K := by
    rw [mem, IsRoot, eval_sub, eval_X, eval_pow, eval_X, sub_eq_zero]
  refine ⟨?_, ?_, ?_⟩
  · exact ((finite_setOfPred_isRoot sep.ne_zero).subset (t := (K : Set F))
      (fun a ha => (root _).mpr ha)).to_subtype
  · intro b
    have h := linear_factor z b
    rw [prod, IsRoot, eval_pow, pow_eq_zero_iff hm] at h
    exact (root _).mp h
  · intro a ha
    rw [linear_count, prod, multiple_count sep ((root _).mpr ha)]

private lemma shift_count {z : B → F} {A : Type} [Finite A] {y : A → F}
    {m : ℕ} (K : Subfield F) (hy : ∀ a, y a ∈ K)
    (count : ∀ a ∈ K, Nat.card {b // z b = a} = m)
    (t : F) (ht : t ∈ K) :
    Nat.card {p : A × B // y p.1 + z p.2 = t} = Nat.card A * m := by
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]

  trans ∑ _ : A, m
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    have h := count (t-y a) (K.sub_mem ht (hy a))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter] at h
    refine Eq.trans (Finset.sum_congr rfl (fun b _ => ?_)) h
    simp only [eq_sub_iff_add_eq', add_comm]
  · simp [Nat.card_eq_fintype_card]

end

variable {K : Type} [Field K] [NumberField K]

private lemma slot {P : Polynomial (𝓞 K)} (D : Pod P)
    (v : FinPlace K) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (red : P.map (Ideal.Quotient.mk v.asIdeal) = (X ^ (size v ^ n) - X)^m)
    {F : Type} [NormedField F] [IsUltrametricDist F]
    (g : D.E →+* F) (hg : ∀ x, ‖g (D.f x)‖ = v.toPlace.abv x)
    (sm : ∀ x : 𝓞 D.E, ‖g x‖ ≤ 1)
    (A : Type) [Finite A] (y : A → 𝓞 K) :
    ResSlot (max 2 (Nat.card {x : resField F // x^(size v ^ n) = x}))
      (fun ab : A × D.B => g (D.f (y ab.1) + D.z ab.2)) := by
  obtain ⟨f,hf,z,hz,j,hj,prod⟩ := D.reduced v red g hg sm
  let := Ideal.Quotient.field v.asIdeal
  obtain ⟨sep, k, mem, lift⟩ := field j hn (size v ^ n) rfl
  obtain ⟨fin,zin,count⟩ := uniform hm k mem sep prod
  let y' (a : A) := residue (integers F) (f (y a))
  have yin (a) : y' a ∈ k := by
    rw [show y' a = _ from DFunLike.congr_fun hj (y a)]
    exact lift _

  let t (ab : A × D.B) := f (y ab.1) + z ab.2
  have ht : (fun ab : A × D.B => g (D.f (y ab.1) + D.z ab.2)) = fun ab => (t ab : F) := by
    funext ab
    rw [map_add, ← hf, ← hz]; rfl
  rw [ht]
  have cn (b : k) : Nat.card {ab // residue (integers F) (t ab) = (b : resField F)}
      = Nat.card A * m := by
    unfold t
    simp only [map_add]
    exact shift_count k yin count b b.property
  refine ⟨fun ab => (t ab).property, k, fin, ?_, ?_, fun a b => (cn a).trans (cn b).symm⟩
  · rw [← Nat.card_congr (Equiv.subtypeEquivRight mem)]
    exact (max_eq_right Finite.one_lt_card).symm
  · intro ab
    change residue (integers F) (t ab) ∈ k
    unfold t
    rw [map_add]
    exact k.add_mem (yin _) (zin _)

theorem padFieldAPI : PadFieldAPI := by
  constructor
  intro K _ _ s
  obtain ⟨P,h⟩ := exists_good s
  obtain ⟨D⟩ := Pod.exists_pod h
  refine ⟨{ E := D.E, f := D.f, B := D.B, z := D.z, bound := D.small h, mix := ?_ }⟩
  intro v hv
  obtain ⟨n,m,hn,hm,red⟩ := h.red v hv
  exact ⟨_, le_max_left .., slot D v hn hm red⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Seed
