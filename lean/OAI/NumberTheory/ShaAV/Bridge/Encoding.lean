module

public import OAI.NumberTheory.ShaAV.Bridge.Timing
public import OAI.NumberTheory.ShaAV.SF.Jets.Arena
import Mathlib.Algebra.BigOperators.Fin

/-!
# The two sums in the shifting formula

Adapted from `ShaFiniteness.Spec.{Encoding,Keys}`. Encode box coordinates
and offsets by ordinary binary rows, then append one special row whose
two horizontal events differ by the desired shift.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

/-- An ordinary row. It uses a multiple (by c) of an ordinary request (i)
and an additional vertical offset (t). -/
structure Row (u : ParamV) where
  i : Fin u.d
  c : ℤ
  bound : |c| ≤ u.W
  t : u.Γ

variable {u : ParamV}

/-- Existence of coefficients for every x and z. -/
def Encodes {I : Type} [Fintype I] (r : I → Row u) : Prop :=
  ∀ x : u.Box, ∀ z : u.Γ, ∃ β : I → ℤ,
    (∀ k, |β k| ≤ u.r) ∧
    (∀ q, ∑ k, β k • (r k).c • q (r k).i = horizV q x) ∧
    (∑ k, β k • (r k).t = z)

structure Encoding (u : ParamV) where
  row : Fin u.cap → Row u
  encodes : Encodes row

private lemma pad_encoding {I : Type} [Fintype I] (hI : Fintype.card I ≤ u.cap)
    (r : I → Row u) (h : Encodes r) : Nonempty (Encoding u) := by
  let N := Fin (u.cap - Fintype.card I)
  let e : Fin u.cap ≃ I ⊕ N := Fintype.equivOfCardEq (by simp [N, Nat.add_sub_of_le hI])
  let R : I ⊕ N → Row u := Sum.elim r (fun _ => ⟨0, 0, by simp, 0⟩)
  refine ⟨R ∘ e, ?_⟩
  intro x z
  obtain ⟨b, hb, hq, hz⟩ := h x z
  let β : I ⊕ N → ℤ := Sum.elim b (fun _ => 0)
  refine ⟨β ∘ e, fun k => ?_, fun q => ?_, ?_⟩
  · rw [Function.comp_apply]
    cases e k
    · exact hb _
    · simp [β]
  · refine (e.sum_comp (fun i => β i • (R i).c • q (R i).i)).trans ?_
    simpa [Fintype.sum_sum_type, R, β] using hq q
  · refine (e.sum_comp (fun i => β i • (R i).t)).trans ?_
    simpa [Fintype.sum_sum_type, R, β] using hz


private lemma binary (u : ParamV) (m n : ℕ) (h : m < 2 ^ n) :
    ∃ b : Fin n → ℤ, (∀ i, |b i| ≤ u.r) ∧ (∑ i, b i * 2 ^ (i:ℕ)) = m := by
  obtain ⟨a, ha⟩ := finFunctionFinEquiv.surjective ⟨m, h⟩
  refine ⟨fun i => a i, fun i => ?_, ?_⟩
  · dsimp only
    rw [abs_le]
    have := u.r_pos
    omega
  · dsimp only
    exact_mod_cast (finFunctionFinEquiv_apply a).symm.trans (congrArg Fin.val ha)

lemma encoding (u : ParamV) : Nonempty (Encoding u) := by
  let n := 6000100 * u.big.t
  let m := u.stride * u.t
  let J := Fin (2 * u.dim)
  let I := (Fin u.d × Fin n) ⊕ (J × Fin m)
  have hI : Fintype.card I ≤ u.cap := by
    simp only [I, J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have et : u.big.t = u.t * (1 + u.dim) := rfl
    have t : u.t ≤ u.r := by rw [u.r_eq]; exact (Nat.lt_two_pow_self).le
    money only [et, t]
  let xbox (i : Fin u.d × Fin n) : Row u :=
    ⟨i.1, 2 ^ (i.2 : ℕ), by
      rw [abs_of_pos (by positivity)]
      have : 2 ^ (i.2 : ℕ) ≤ u.W := (Nat.pow_le_pow_right (by decide) i.2.isLt.le).trans
        (le_of_eq u.W_dyadic.symm)
      exact_mod_cast this, 0⟩
  let basis (j : J) : u.Γ := Pi.single j 1
  let off (i : J × Fin m) : Row u := ⟨0, 0, by simp, (2 ^ (i.2 : ℕ) : ℤ) • basis i.1⟩
  apply pad_encoding hI (Sum.elim xbox off)
  intro x z
  choose a ha hx using fun i => binary u (x i) n ((x i).isLt.trans_eq u.W_dyadic)
  choose b hb hz using fun j => binary u (z j).val m ((z j).val_lt.trans_eq u.D_dyadic)
  refine ⟨Sum.elim (fun i => a i.1 i.2) (fun i => b i.1 i.2),
    fun | .inl i => ha .. | .inr i => hb .., fun q => ?_, ?_⟩
  · simp only [I, Sum.elim_inl, Sum.elim_inr, zero_smul, mul_zero, Finset.sum_const_zero,
      add_zero, Fintype.sum_sum_type, Fintype.sum_prod_type, xbox, off, ← mul_smul,
      ← Finset.sum_smul, hx, horizV]
  · simp only [I, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      xbox, off, ← mul_smul, smul_zero, Finset.sum_const_zero, zero_add, ← Finset.sum_smul, hz]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp [basis, Pi.single_apply]

def Job.shift (j : Job u) (ℓ : Bool) : u.Γ := if ℓ then j.τ else 0

namespace Encoding

variable (R : Encoding u) (j : Job u)

def hor (q : Fin u.d → u.Γ) (ℓ : Bool) : u.Index → u.Γ
  | none => j.shift ℓ
  | some k => (R.row k).c • q (R.row k).i

def ver (q : Fin u.d → u.Γ) : u.Index → u.Γ
  | none => ∑ i, j.edge i • q i
  | some k => (R.row k).c • q (R.row k).i + (R.row k).t

lemma keys {M : Type} (x : M → u.Box) (z : M → u.Γ) (b : M → Fin u.r) :
    ∃ β : u.Index → M → ℤ,
      (∀ i m, |β i m| ≤ u.r) ∧
      (∀ q ℓ m, horizV q (x m) + (if ℓ = true then (b m : ℕ) • j.τ else 0) =
        ∑ i, β i m • R.hor j q ℓ i) ∧
      (∀ q m, tagV q j.edge (x m) (z m) (b m) = ∑ i, β i m • R.ver j q i) := by
  choose c hc hx hz using fun m => R.encodes (x m) (z m)
  refine ⟨fun i m => Option.elim i (b m) (c m), ?_, ?_, ?_⟩
  · rintro (_|k) m
    · change |(b m : ℤ)| ≤ _
      rw [abs_le]
      omega
    · exact hc m k
  · intro q ℓ m
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, hor, hx, Job.shift, natCast_zsmul]
    rw [apply_ite (_ • ·), smul_zero, add_comm]
  · intro q m
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, ver, smul_add, Finset.sum_add_distrib, hx, hz]
    simp only [tagV, horizV, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    abel

end Encoding

end SAV.Bridge
