module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weighted.Monomial
public import OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne.Linear
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # From cyclic normal form to a matrix identity -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne

open Function Module

section Cycle

variable {I J : Type} (q : I → ℚ) (e : (Σ i, Fin (q i).den) ≃ J)

def form : Weighted J where
  perm := (e.symm.trans (Equiv.sigmaCongrRight fun _ => Equiv.addRight (-1))).trans e
  weight j := if (e.symm j).2 = 0 then (q (e.symm j).1).num else 0

lemma perm_form (i : I) (k : Fin (q i).den) :
    (form q e).perm (e ⟨i, k⟩) = e ⟨i, k-1⟩ := by
  simp [form, sub_eq_add_neg]

lemma weight_form (i : I) (k : Fin (q i).den) :
    (form q e).weight (e ⟨i, k⟩) = if k = 0 then (q i).num else 0 := by
  exact congrArg (fun j : Σ i, Fin (q i).den => if j.2 = 0 then (q j.1).num else 0)
    (e.symm_apply_apply ⟨i, k⟩)

lemma reduced_form : (form q e).Reduced := by
  intro j
  obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective j
  have iter (n : ℕ) :
      ((form q e).perm ^ n) (e ⟨i, k⟩) = e ⟨i, k - Fin.ofNat _ n⟩ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : Fin.ofNat (q i).den (n+1) = Fin.ofNat _ n + 1 := Fin.ext (Nat.add_mod ..)
      rw [pow_succ', Equiv.Perm.mul_apply, ih, perm_form, hs, sub_sub]
  have hp (n : ℕ) : (form q e).period (e ⟨i, k⟩) ∣ n ↔ (q i).den ∣ n := by
    rw [Weighted.period, ← isPeriodicPt_iff_minimalPeriod_dvd]
    change ((form q e).perm ^ n) (e ⟨i, k⟩) = _ ↔ _
    rw [iter, e.injective.eq_iff]
    simp [Fin.ext_iff, Nat.dvd_iff_mod_eq_zero]
  rw [Nat.dvd_antisymm ((hp _).mpr dvd_rfl) ((hp _).mp dvd_rfl)]
  refine ⟨k.val, k.isLt, (q i).num, (q i).reduced.symm, fun b hb => ?_⟩
  rw [iter, weight_form]
  refine if_congr ?_ rfl rfl
  rw [sub_eq_zero, eq_comm (a := k), Fin.ext_iff]
  simp [Nat.mod_eq_of_lt hb]

end Cycle

variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V]
variable {σ : K →+* K} {F : V →ₛₗ[σ] V} {p : K}

lemma basis_form (n : ℕ) (hd : finrank K V = n) (nf : Normal p F) :
    ∃ (M : Weighted (Fin n)) (b : Basis (Fin n) K V),
      M.Reduced ∧ ∀ j, F (b (M.perm j)) = p ^ M.weight j • b j := by
  subst n
  obtain ⟨I, inst, q, v, rel, card, span⟩ := nf
  have h : Fintype.card (Σ i, Fin (q i).den) = finrank K V := by simpa using card
  let e := Fintype.equivFinOfCardEq h
  let b := (basisOfTopLeSpanOfCardEqFinrank _ span.ge h).reindex e
  have hb (i : I) (k) : b (e ⟨i, k⟩) = F^[k.val] (v i) := by
    unfold b
    rw [Basis.reindex_apply, Equiv.symm_apply_apply,
      coe_basisOfTopLeSpanOfCardEqFinrank]
  refine ⟨_, b, reduced_form q e, fun j => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective j
  rw [perm_form, hb, weight_form, hb, ← iterate_succ_apply' F, Nat.succ_eq_add_one]
  have hc := cycle_step (k - 1)
  rw [sub_add_cancel] at hc
  rcases hc with ⟨rfl, h⟩ | ⟨hne, h⟩
  · rw [ite_eq_left rfl, h, rel]
    rfl
  · rw [ite_eq_right hne, zpow_zero, one_smul, h]

variable (σ) {n : ℕ}

def operator (X : Matrix (Fin n) (Fin n) K) :
    (Fin n → K) →ₛₗ[σ] (Fin n → K) where
  toFun v := X.mulVec (σ ∘ v)
  map_add' x y := by rw [← Matrix.mulVec_add]; congr 1; ext; simp
  map_smul' a x := by rw [← Matrix.mulVec_smul]; congr 1; ext; simp

lemma operator_injective (X : (Matrix (Fin n) (Fin n) K)ˣ) :
    Injective (operator σ X.val) := by
  intro v w h
  change X.val.mulVec _ = X.val.mulVec _ at h
  have h' := congrArg (X⁻¹).val.mulVec h
  simp at h'
  exact funext fun i => σ.injective (congrFun h' i)

theorem matrix_form (u : Kˣ) (solve : Solvable σ u.val)
    (X : (Matrix (Fin n) (Fin n) K)ˣ) :
    ∃ (H : (Matrix (Fin n) (Fin n) K)ˣ) (M : Weighted (Fin n)),
      M.Reduced ∧ X.val * σ.mapMatrix H.val = H.val * M.monomial u := by
  obtain ⟨M, b, red, hb⟩ := basis_form n (Module.finrank_fin_fun _)
    (normal solve (operator_injective σ X))
  let e := Pi.basisFun K (Fin n)
  let H : (Matrix (Fin n) (Fin n) K)ˣ :=
    ⟨e.toMatrix b, b.toMatrix e, by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self],
      by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]⟩
  have hH (i j) : H.val i j = b j i := by simp [H, e, Basis.toMatrix_apply]
  refine ⟨H, M, red, ?_⟩
  ext i j
  obtain ⟨k, rfl⟩ := M.perm.surjective j
  rw [M.mul_monomial_apply_perm, hH, Units.val_zpow_eq_zpow_val, mul_comm, Matrix.mul_apply]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hH]
  exact congrFun (hb k) i

end OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne
