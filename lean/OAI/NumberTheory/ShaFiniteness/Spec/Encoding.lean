module

public import OAI.NumberTheory.ShaFiniteness.Jets.Arena
import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordinary binary rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


/-- An ordinary row. It uses a multiple (by c) of an ordinary request (i)
and an additional vertical offset (t). -/
structure Row (u : Param) where
  i : Fin u.d
  c : ℤ
  bound : |c| ≤ u.W
  t : u.Γ

variable {u : Param}

/-- Existence of coefficients for every x and z. -/
def Encodes {I : Type} [Fintype I] (r : I → Row u) : Prop :=
  ∀ x : u.Box, ∀ z : u.Γ, ∃ β : I → ℤ,
    (∀ k, |β k| ≤ u.r) ∧
    (∀ q, ∑ k, β k • (r k).c • q (r k).i = horiz q x) ∧
    (∑ k, β k • (r k).t = z)

structure Encoding (u : Param) where
  row : Fin u.cap → Row u
  encodes : Encodes row

private lemma pad_encoding {I : Type} [Fintype I] (hI : Fintype.card I ≤ u.cap)
    (r : I → Row u) (h : Encodes r) : Nonempty (Encoding u) := by
  let N := Fin (u.cap - Fintype.card I)
  let e : Fin u.cap ≃ I ⊕ N := Fintype.equivOfCardEq (by simp [N,Nat.add_sub_of_le hI])
  let R : I ⊕ N → Row u := Sum.elim r (fun _ => ⟨0,0,by simp,0⟩)
  refine ⟨R ∘ e, ?_⟩
  intro x z
  obtain ⟨b,hb,hq,hz⟩ := h x z
  let β : I ⊕ N → ℤ := Sum.elim b (fun _ => 0)
  refine ⟨β ∘ e, fun k => ?_, fun q => ?_, ?_⟩
  · rw [Function.comp_apply]
    cases e k
    · exact hb _
    · simp [β]
  · refine (e.sum_comp (fun i => β i • (R i).c • q (R i).i)).trans ?_
    simpa [Fintype.sum_sum_type,R,β] using hq q
  · refine (e.sum_comp (fun i => β i • (R i).t)).trans ?_
    simpa [Fintype.sum_sum_type,R,β] using hz


private lemma binary (u : Param) (m n : ℕ) (h : m < 2^n) :
    ∃ b : Fin n → ℤ, (∀ i, |b i| ≤ u.r) ∧ (∑ i, b i * 2 ^ (i:ℕ)) = m := by
  obtain ⟨a,ha⟩ := finFunctionFinEquiv.surjective ⟨m,h⟩
  refine ⟨fun i => a i, fun i => ?_, ?_⟩
  · dsimp only
    rw [abs_le]
    have := u.r_pos
    omega
  · dsimp only
    exact_mod_cast (finFunctionFinEquiv_apply a).symm.trans (congrArg Fin.val ha)

lemma encoding (u : Param) : Nonempty (Encoding u) := by
  let n := 6000100 * u.t
  let m := (100 * Param.B) * u.t
  let I := (Fin u.d × Fin n) ⊕ Fin m ⊕ Fin m
  have hI : Fintype.card I ≤ u.cap := by
    simp only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,n,m]
    have t : u.t ≤ u.r := by rw [u.r_eq]; exact (Nat.lt_two_pow_self).le
    money only [t]
  let xbox (i : Fin u.d × Fin n) : Row u :=
    ⟨i.1, 2^(i.2:ℕ), by
      rw [abs_of_pos (by positivity)]
      have : 2^(i.2:ℕ) ≤ u.W := (Nat.pow_le_pow_right (by decide) i.2.isLt.le).trans
        (le_of_eq u.W_dyadic.symm)
      exact_mod_cast this, 0⟩
  let off (e : u.Γ) (j : Fin m) : Row u := ⟨0,0,by simp,(2^(j:ℕ) : ℤ) • e⟩
  apply pad_encoding hI (Sum.elim xbox (Sum.elim (off (1,0)) (off (0,1))))
  intro x z
  choose a ha hx using fun i => binary u (x i) n ((x i).isLt.trans_eq u.W_dyadic)
  obtain ⟨b,hb,h₁⟩ := binary u z.1.val m (z.1.val_lt.trans_eq u.D_dyadic)
  obtain ⟨c,hc,h₂⟩ := binary u z.2.val m (z.2.val_lt.trans_eq u.D_dyadic)
  refine ⟨Sum.elim (fun i => a i.1 i.2) (Sum.elim b c),
    fun | .inl i => ha .. | .inr (.inl j) => hb j | .inr (.inr j) => hc j,
    fun q => ?_, ?_⟩
  · simp only [I, Sum.elim_inl, Sum.elim_inr, zero_smul, mul_zero, Finset.sum_const_zero,
      add_zero, Fintype.sum_sum_type,Fintype.sum_prod_type,xbox,off,← mul_smul,
      ← Finset.sum_smul,hx,horiz]
  · simp only [I,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,xbox,off,← mul_smul,
      smul_zero,Finset.sum_const_zero,zero_add,← Finset.sum_smul,h₁,h₂]
    ext <;> simp

end OAI.NumberTheory.ShaFiniteness.Spec
