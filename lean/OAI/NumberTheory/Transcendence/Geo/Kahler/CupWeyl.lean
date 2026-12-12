module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.CupOp
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
Existence of Weyl star from Hard Lefschetz, hence Lefschetz form. Base change.
-/

@[expose] public section
noncomputable section

open Function Module

namespace OAI.NumberTheory.Transcendence.CupOp

variable {R S : Type*} {M N : ℤ → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
  [Field R] [∀ i, Module R (M i)] [Field S] [∀ i, Module S (N i)]
  {c : CupOp R M} {b : CupOp S N} {d : ℕ} {x : M 2} {i : ℤ}

lemma Primitive.powMul_eq_zero {n : ℕ} {y : M ((d:ℤ)-n)} (hy : c.Primitive d x n y)
    {m : ℕ} (hm : n < m) (h : m*2+((d:ℤ)-n)=i) : c.powMul x m h y = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + (n+1) := ⟨_, (Nat.sub_add_cancel hm).symm⟩
  rw [powMul_add _ _ _ _ _ rfl, hy.powMul, map_zero]

namespace HardLefschetz

variable (L : c.HardLefschetz d x) (hb : ∀ j, j < 0 → Subsingleton (M j))
include L hb

/-- Extend maps specified on primitive strings. -/
lemma exists_linear_string {V : Type*} [AddCommGroup V] [Module R V]
    (F : ∀ n r : ℕ, r ≤ n → r*2+((d:ℤ)-n)=i → (M ((d:ℤ)-n) →ₗ[R] V)) :
    ∃ w : M i →ₗ[R] V, ∀ n r : ℕ, (hr : r ≤ n) → ∀ (h : r*2+((d:ℤ)-n)=i) y,
      c.Primitive d x n y → w (c.powMul x r h y) = F n r hr h y := by
  suffices ∀ m, ∃ w : M i →ₗ[R] V, ∀ n r : ℕ, n < m → (hr : r ≤ n) →
      ∀ (h : r*2+((d:ℤ)-n)=i) y, c.Primitive d x n y →
      w (c.powMul x r h y) = F n r hr h y by
    obtain ⟨w, hw⟩ := this (d+1)
    refine ⟨w, fun n r hr h y hy => ?_⟩
    by_cases hn : n < d+1
    · exact hw n r hn hr h y hy
    have := hb ((d:ℤ)-n) (by omega)
    rw [Subsingleton.elim y 0]
    simp
  intro m
  induction m with
  | zero => exact ⟨0, fun n _ hn => (Nat.not_lt_zero n hn).elim⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    by_cases e : ∃ r : ℕ, r ≤ m ∧ r*2+((d:ℤ)-m)=i
    swap
    · exact ⟨w, fun n r hn hr h => hw n r
        (lt_of_le_of_ne (by omega) (by rintro rfl; exact e ⟨r,hr,h⟩)) hr h⟩
    obtain ⟨r,hr,h⟩ := e
    let u := LinearEquiv.ofBijective _ (L m)
    refine ⟨w + (F m r hr h - w ∘ₗ c.powMul x r h) ∘ₗ
      u.symm.toLinearMap ∘ₗ c.powMul x (m-r) (by omega), ?_⟩
    intro n s hn hs h' y hy
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    rcases (Nat.lt_succ_iff.mp hn).lt_or_eq with hn | rfl
    · rw [← c.powMul_add x (m-r) s (by omega) h', hy.powMul_eq_zero (show n < m-r+s by omega),
        map_zero, map_zero, add_zero]
      exact hw n s hn hs h' y hy
    obtain rfl : r = s := by omega
    have hh : c.powMul x (n-r) (by omega) (c.powMul x r h y) = u y := by
      rw [← c.powMul_add x (n-r) r (by omega) h]
      simp [Nat.sub_add_cancel hr, u]
    rw [hh]; simp

lemma exists_weyl (i : ℤ) : ∃ w, c.Weyl d x i w :=
  L.exists_linear_string hb fun n r hr h =>
    ((-1)^r * r.factorial / (n-r).factorial : R) • c.powMul x (n-r) (by omega)

lemma exists_lefForm (i : ℤ) : ∃ B, c.LefForm d x i B := by
  obtain ⟨w, hw⟩ := L.exists_weyl hb i
  exact ⟨_, L, w, hw, rfl⟩

end HardLefschetz

lemma Weyl.bijective [CharZero R] {w : M i →ₗ[R] M (2*(d:ℤ)-i)}
    (hw : c.Weyl d x i w) (L : c.HardLefschetz d x) (hb : ∀ j, j < 0 → Subsingleton (M j)) :
    Bijective w := by
  obtain ⟨v, hv⟩ := L.exists_linear_string (i := 2*(d:ℤ)-i) (V := M i) hb fun n r hr h =>
    ((-1)^(n-r) * (n-r).factorial / r.factorial : R)⁻¹ • c.powMul x (n-r) (by omega)
  have aux (n r : ℕ) : ((-1)^r * r.factorial / (n-r).factorial : R) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  suffices (∀ a, v (w a) = a) ∧ (∀ a, w (v a) = a) from
    ⟨LeftInverse.injective this.1, LeftInverse.surjective this.2⟩
  constructor
  · intro a
    induction a using L.induction hb with
    | zero => simp
    | add _ _ h h' => simp [h, h']
    | str n r hr h y hy =>
      rw [hw n r hr h y hy, map_smul, hv n (n-r) (by omega) _ y hy, LinearMap.smul_apply]
      simp only [Nat.sub_sub_self hr, smul_inv_smul₀ (aux _ _)]
  · intro a
    induction a using L.induction hb with
    | zero => simp
    | add _ _ h h' => simp [h, h']
    | str n r hr h y hy =>
      rw [hv n r hr h y hy, LinearMap.smul_apply, map_smul, hw n (n-r) (by omega) _ y hy]
      have hne := aux n (n-r)
      simp only [Nat.sub_sub_self hr] at *
      exact inv_smul_smul₀ hne _

section

variable [Algebra R S] [∀ i, Module R (N i)] [∀ i, IsScalarTower R S (N i)]
  {f : ∀ i, M i →ₗ[R] N i}
  (hf : c.Maps b (fun i => f i)) (bc : ∀ i, IsBaseChange S (f i))

include hf bc

lemma Maps.hardLefschetz_baseChange :
    b.HardLefschetz d (f 2 x) ↔ c.HardLefschetz d x := by
  refine forall_congr' fun n => ?_
  rw [← FaithfullyFlat.lTensor_bijective_iff_bijective R S,
      ← (bc ((d:ℤ)-n)).equiv.bijective.of_comp_iff,
      ← (bc ((d:ℤ)+n)).equiv.bijective.of_comp_iff']
  refine iff_of_eq (congrArg Bijective (funext fun a => ?_))
  simp only [Function.comp_apply]
  induction a using TensorProduct.inductionOn with
  | add _ _ h h' => simp [h, h']
  | tmul => rw [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul,
      map_smul, hf.powMul]

variable [Module.Finite R (M 0)]

lemma Maps.volTrace_baseChange (L : c.HardLefschetz d x)
    (H : b.HardLefschetz d (f 2 x)) (z : M (2*(d:ℤ))) :
    H.volTrace (f _ z) = algebraMap R S (L.volTrace z) := by
  obtain ⟨z, rfl⟩ := (L.bijective d (j := 0) (by omega) (by omega)).2 z
  rw [hf.powMul, H.volTrace_powMul, L.volTrace_powMul]
  let B := finBasis R (M 0)
  rw [LinearMap.trace_eq_matrix_trace _ B,
    LinearMap.trace_eq_matrix_trace _ ((bc 0).basis B)]
  unfold Maps at hf
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, LinearMap.toMatrix_apply,
    IsBaseChange.basis_apply, ← hf, IsBaseChange.basis_repr_comp_apply]

lemma Maps.lefForm_baseChange (hn : ∀ j, j < 0 → Subsingleton (M j))
    {B : M i →ₗ[R] M i →ₗ[R] R} {C : N i →ₗ[S] N i →ₗ[S] S}
    (hB : c.LefForm d x i B) (hC : b.LefForm d (f 2 x) i C)
    (z z' : M i) : C (f i z) (f i z') = algebraMap R S (B z z') := by
  obtain ⟨L,w,hw,rfl⟩ := hB
  obtain ⟨H,v,hv,rfl⟩ := hC
  have hh : c.Maps b (fun i => (f i).toAddMonoidHom) := hf
  have ww : f _ (w z') = v (f _ z') := by
    simpa using hh.weyl one_ne_zero (one_smul S _).symm (algebraMap R S)
      (fun j r z => by simp) L hn hw hv z'
  rw [H.form_apply, L.form_apply, ← ww, ← hf, hf.volTrace_baseChange bc L H, map_zsmul]

end

end OAI.NumberTheory.Transcendence.CupOp
