module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Generic
import OAI.NumberTheory.Langlands.TeichMul
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Trace weights

Over a geometric point of A / I, form averages of the finitely many points
of B, with Witt coefficients. Obtain trace ideals containing Teichmuller
weights up to an error in p.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop

open AG Function

open _root_.WittVector WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "W" => WittVector p
local notation "T" => teichmuller p

/-- Inverse Frobenius iterate. -/
def rt (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    (k : ℕ) : A →+* A := pfrobPow A p (-(k : ℤ))

lemma rt_pow {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p] (k : ℕ) (a : A) :
    rt p k a ^ p ^ k = a := by
  have h (l : ℕ) (x : A) : pfrobPow A p l x = x ^ p ^ l := by
    induction l with
    | zero => simp
    | succ n hn =>
      rw [Nat.cast_succ, pfrobPow_succ, hn, pfrob_apply, ← pow_mul, pow_succ]
  rw [← h, rt, ← RingHom.comp_apply, ← pfrobPow_add, add_neg_cancel, pfrobPow_zero]
  rfl

variable {A : Type} [CommRing A]
variable {B : Type} [CommRing B]
variable [Algebra A B]
variable {E : Type} [Field E] [Algebra A E]

private lemma nonzero_trace [Fintype (B →ₐ[A] E)] [Nonempty (B →ₐ[A] E)] :
    ∃ b : B, (∑ σ : B →ₐ[A] E, σ b) ≠ 0 := by
  have lin : LinearIndependent E (fun σ : B →ₐ[A] E ↦ (σ : B → E)) :=
    (linearIndependent_monoidHom B E).comp ((↑) : (B →ₐ[A] E) → B →* E) (by
      intro σ τ h; ext b; exact DFunLike.congr_fun h b)
  by_contra! h
  have hz : ∑ σ : B →ₐ[A] E, (1 : E) • (σ : B → E) = 0 := by
    ext b
    simp only [one_smul, Finset.sum_apply]
    exact h b
  obtain ⟨σ⟩ := ‹Nonempty (B →ₐ[A] E)›
  exact one_ne_zero ((Fintype.linearIndependent_iff.mp lin) _ hz σ)

variable [Fintype (B →ₐ[A] E)]

private def tr (A : Type) [CommRing A] [Algebra A B] [Algebra A E]
    [Fintype (B →ₐ[A] E)] (w : W B) : W E :=
  ∑ σ : B →ₐ[A] E, WittVector.map σ.toRingHom w

private lemma tr_invariant (w : W B) (i : ℕ) (τ : E ≃ₐ[A] E) :
    τ ((tr A w).coeff i) = (tr A w).coeff i := by
  suffices WittVector.map τ.toRingEquiv.toRingHom (tr A w) = tr A w from
    congrArg (fun v : W E ↦ v.coeff i) this
  unfold tr
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.mk (τ.toAlgHom.comp) (τ.symm.toAlgHom.comp)
      (by intro σ; ext; exact τ.symm_apply_apply _) (by intro σ; ext; exact τ.apply_symm_apply _))
  intro σ
  ext
  rfl

private lemma tr_bounded (h : Roof p A B) [CharP E p] :
    ∃ D : Subalgebra A E, D.toSubmodule.FG ∧
      ∀ (w : W B) i, ∃ k : ℕ, ((tr A w : W E).coeff i) ^ p ^ k ∈ D := by
  obtain ⟨s, hs⟩ := h.generated
  let S : Set E := Set.range (fun x : (B →ₐ[A] E) × s ↦ x.1 x.2)
  let D := Algebra.adjoin A S
  refine ⟨D, fg_adjoin_of_finite (Set.finite_range _) ?_, ?_⟩
  · rintro _ ⟨⟨σ, b⟩, rfl⟩
    exact (h.integral.1 (b : B)).map σ
  let C := Subalgebra.perfectClosure D E p
  have sub (σ : B →ₐ[A] E) (b : B) : σ b ∈ C := by
    have le : Algebra.adjoin A (s : Set B) ≤ D.comap σ :=
      Algebra.adjoin_le_iff.mpr fun x hx ↦
        show σ x ∈ D from Algebra.subset_adjoin (show σ x ∈ S from ⟨⟨σ, ⟨x, hx⟩⟩, rfl⟩)
    obtain ⟨k, hk⟩ := hs b
    exact Subalgebra.mem_perfectClosure_iff.mpr ⟨k, ⟨_, le hk⟩, map_pow σ b _⟩
  intro w i
  let v := ∑ σ : B →ₐ[A] E,
    WittVector.map (σ.toRingHom.codRestrict C (sub σ)) w
  have e : WittVector.map C.val.toRingHom v = tr A w := by
    unfold v tr
    rw [map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ext
    rfl
  rw [← e]

  obtain ⟨k, d, he⟩ := Subalgebra.mem_perfectClosure_iff.mp (v.coeff i).2
  refine ⟨k, ?_⟩
  change ((v.coeff i : E) ^ p ^ k) ∈ D
  rw [← he]
  exact d.2

variable [ZeroCast A p] [PerfectRing A p]

private lemma tr_denom (h : Roof p A B) (c : Conducts A E) :
    ∃ d : A, algebraMap A E d ≠ 0 ∧
      ∀ k (w : W B),
        ∃ v : W A, WittVector.map (algebraMap A E) v =
          T (algebraMap A E (rt p k d)) * tr A w := by
  have : ZeroCast E p := .algebra A E p
  have : CharP E p := ZeroCast.charP ..
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨D, hf, hb⟩ := tr_bounded (E := E) h
  obtain ⟨d, ne, den⟩ := c _ hf
  refine ⟨d, ne, fun k w ↦ ?_⟩
  let y : W E := T (algebraMap A E (rt p k d)) * tr A w
  have each (i : ℕ) : ∃ a, algebraMap A E a = y.coeff i := by
    unfold y
    rw [coeff_teichmuller_mul]
    let x := (tr A w : W E).coeff i
    obtain ⟨n, hn⟩ := hb w i
    have hx : x ^ p ^ (k+n) ∈ D := by
      rw [Nat.add_comm, pow_add, pow_mul]
      exact D.pow_mem hn _
    obtain ⟨a, ha⟩ := den _ hx (fun τ ↦ by rw [map_pow, show τ x = x from tr_invariant w i τ])
    obtain ⟨m, hm⟩ : ∃ m, p^n * p^i = m+1 :=
      Nat.exists_eq_succ_of_ne_zero (by positivity)
    refine ⟨rt p (k+n) (d^m * a), ?_⟩

    apply iterateFrobenius_inj E p (k+n)
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, rt_pow, map_mul,
      ha, ← mul_assoc, map_pow, ← pow_succ, mul_pow]
    congr 1
    rw [← hm, ← pow_mul, pow_add, mul_comm (p^i), mul_assoc, pow_mul _ (p^k),
      ← map_pow _ (rt p k d), rt_pow]
  choose b hb' using each
  exact ⟨.mk' b, WittVector.ext hb'⟩

/-- Given any nonzero function at the point, we find another nonzero function
`t` divisible by it and weights averaging Witt vectors from B back into A.
The weight sum has prescribed first coordinate, a p-power root of t. -/
lemma Roof.weights [PerfectRing B p] [Nonempty (B →ₐ[A] E)]
    (h : Roof p A B) (c : Conducts A E) (s : A) (hs : algebraMap A E s ≠ 0) :
    ∃ t : A, s ∣ t ∧ algebraMap A E t ≠ 0 ∧
      ∀ k, ∃ g : (B →ₐ[A] E) → W E,
        constantCoeff (∑ σ, g σ) = algebraMap A E (rt p k t) ∧
        ∀ w : W B, ∃ v, WittVector.map (algebraMap A E) v =
          ∑ σ, g σ * WittVector.map σ.toRingHom w := by
  have : ZeroCast B p := .algebra A B p
  have : ZeroCast E p := .algebra A E p
  have : CharP E p := ZeroCast.charP ..
  obtain ⟨d, hd, den⟩ := tr_denom h c
  obtain ⟨b, hb⟩ := nonzero_trace (A := A) (B := B) (E := E)
  obtain ⟨v, hv⟩ := den 0 (T b)
  have e : algebraMap A E (constantCoeff v) =
      algebraMap A E d * (∑ σ : B →ₐ[A] E, σ b) := by
    change constantCoeff (WittVector.map (algebraMap A E) v) = _
    rw [hv, map_mul, constantCoeff_apply, teichmuller_coeff_zero,
      show rt p 0 d = d by simp [rt], tr, map_sum]
    simp only [constantCoeff_apply, map_coeff, teichmuller_coeff_zero]
    rfl

  refine ⟨s * constantCoeff v, dvd_mul_right .., ?_, fun k ↦ ?_⟩
  · rw [map_mul, e]
    exact mul_ne_zero hs (mul_ne_zero hd hb)
  refine ⟨fun σ ↦ WittVector.map (algebraMap A E) (T (rt p k s)) *
    (T (algebraMap A E (rt p k d)) * WittVector.map σ.toRingHom (T (rt p k b))), ?_, ?_⟩
  · apply iterateFrobenius_inj E p k
    dsimp only
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow (algebraMap A E),
      rt_pow, map_mul, e,
      ← Finset.mul_sum, ← Finset.mul_sum, map_mul, map_mul, map_sum,
      mul_pow, mul_pow, sum_pow_char_pow]
    simp only [constantCoeff_apply, map_coeff, teichmuller_coeff_zero,
      ← map_pow _ (rt p k _), rt_pow]
    rfl
  · intro w
    obtain ⟨u, hu⟩ := den k (T (rt p k b) * w)
    exact ⟨T (rt p k s) * u, by
      rw [map_mul, hu]; simp only [tr, map_mul, Finset.mul_sum, mul_assoc]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Drop
