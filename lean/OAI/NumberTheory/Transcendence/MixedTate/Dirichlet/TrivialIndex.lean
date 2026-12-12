module

public import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Index
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! The trivial-character subfamily in the Dirichlet list is
exactly the odd zeta values. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.DLIndex

open DirichletCharacter

def zeta (j : ℕ) : DLIndex where
  n := 2*j + 3
  N := 1
  χ := 1
  two_le := by omega
  positive := by decide
  prim := conductor_one
  parity := by
    rw [MulChar.one_apply isUnit_one.neg, show 2*j+3-1 = 2 * (j+1) by omega, pow_mul]
    simp

lemma zeta_injective : Function.Injective zeta := by
  intro i j h
  simpa [zeta] using congrArg n h

lemma zeta_val (j : ℕ) : (zeta j).val = riemannZeta (2*j+3) := by
  have e : (fun m : ℕ => (zeta j).χ m) = 1 := by
    funext m
    rw [show (m : ZMod (zeta j).N) = 1 from Subsingleton.elim (m : ZMod 1) 1, map_one]
    rfl
  rw [val, e, LSeries_one_eq_riemannZeta (zeta j).one_lt_re]
  simp [zeta]

lemma exists_zeta (i : DLIndex) (h : i.χ = 1) : ∃ j, zeta j = i := by
  obtain ⟨n,N,χ,hn,hN,hp,e⟩ := i
  change χ = 1 at h
  subst χ
  have : NeZero N := ⟨hN.ne'⟩
  have h : N = 1 := hp.symm.trans conductor_one
  subst N
  rw [MulChar.one_apply isUnit_one.neg] at e
  have even : _root_.Even (n-1) := by
    by_contra h
    rw [(Nat.not_even_iff_odd.mp h).neg_one_pow] at e
    norm_num at e
  obtain ⟨k,hk⟩ := even
  have : ∃ j, n = 2*j+3 := ⟨k-1, by omega⟩
  obtain ⟨j,rfl⟩ := this
  exact ⟨j,rfl⟩

def equiv : ℕ ⊕ Nontriv ≃ DLIndex :=
  Equiv.ofBijective (Sum.elim zeta Subtype.val) (by
    constructor
    · have ne (n) (i : Nontriv) : zeta n ≠ i.1 :=
        fun h => i.2 (by rw [← h]; rfl)
      rintro (n|i) (m|j) h
      · rw [zeta_injective h]
      · exact (ne _ _ h).elim
      · exact (ne _ _ h.symm).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro i
      by_cases h : i.χ = 1
      · obtain ⟨j,rfl⟩ := exists_zeta i h
        exact ⟨.inl j,rfl⟩
      · exact ⟨.inr ⟨i,h⟩,rfl⟩)

end OAI.NumberTheory.Transcendence.MixedTate.DLIndex
