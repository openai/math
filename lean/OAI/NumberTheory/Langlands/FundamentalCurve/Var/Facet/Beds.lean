module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Fan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.AuxPath
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Process

/-!
# Equal-weight fans as two-tier expansions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet

open Matrix MatrixVolume.Process

variable (M : ModeAlg) {ι κ : Type} [Fintype κ]

private lemma inflate_buds (T : M.Sq κ) (c : κ → ℕ) (U : M.Rect ι κ)
    (e : MatrixVolume.Copies c ≃ ι)
    (hu : ∀ i j, U (e i) j = (Real.sqrt (c i.1))⁻¹ • M.eye _ i.1 j) :
    (M.strip (M.inflate U 1 T)).submatrix e e =
      MatrixVolume.buds c (M.strip T) := by
  classical
  let a (i : κ) := (Real.sqrt (c i))⁻¹
  have h1 (Z : M.Sq κ) (i j) : (U * Z) (e i) j = a i.1 • Z i.1 j := by
    rw [mul_apply]
    simp_rw [hu, smul_mul_assoc, ← Finset.smul_sum]
    change _ • (M.eye κ * Z) i.1 j = _
    rw [M.eye_mul]
  have h2 (Y : M.Rect ι κ) (i j) : (Y * Uᴴ) i (e j) = a j.1 • Y i j.1 := by
    rw [mul_apply]
    simp_rw [conjTranspose_apply, hu, star_smul, star_trivial, mul_smul_comm, ← Finset.smul_sum]
    change _ • (Y * (M.eye κ)ᴴ) i j.1 = _
    rw [M.conjTranspose_eye, M.mul_eye]
  rw [ModeAlg.inflate, one_smul, one_smul, M.strip_add, M.sandwich_apply,
    MatrixVolume.buds]
  change (M.strip _).submatrix e e + (M.strip _).submatrix e e = _
  congr 1
  · rw [← M.strip_submatrix, M.eye_submatrix e.injective, M.eye_eq, M.strip_one]
  ext i j : 1
  rw [submatrix_apply, M.strip_apply, h2, h1, smul_smul, M.eye_eq,
    of_apply, _root_.mul_inv_rev, ← M.strip_one, ← M.strip_sub]
  rfl

variable {B : ℕ} (e : ι ≃ κ × Fin B)

def slow : Slots (fun _ : κ => true) B ≃ ι :=
  (Equiv.sigmaEquivProd _ _).trans e.symm

lemma bed_buds (s : ℝ) :
    (M.strip (M.bed e s)).submatrix (slow e) (slow e) =
      MatrixVolume.buds (MatrixVolume.counts (fun _ => true) B) (M.strip (s • M.eye _)) := by
  have h : M.inflate (M.fan e) 1 (s • M.eye _) = M.bed e s := by
    rw [ModeAlg.inflate, ← sub_smul, one_smul, map_smul, M.sandwich_apply, M.mul_eye]
    rfl
  rw [← h]
  refine inflate_buds M _ _ _ _ (fun i j => ?_)
  change M.fan e (e.symm (i.1,i.2)) j = _
  rw [M.fan_apply, e.apply_symm_apply]
  rfl

abbrev flag (κ : Type) : κ ⊕ κ → Bool := Sum.elim (fun _ => true) (fun _ => false)

def doubleSlots : Slots (flag κ) B ≃ ι ⊕ κ where
  toFun
  | ⟨.inl i,t⟩ => .inl (e.symm (i,t))
  | ⟨.inr i,_⟩ => .inr i
  invFun
  | .inl i => ⟨.inl (e i).1,(e i).2⟩
  | .inr i => ⟨.inr i,(0 : Fin 1)⟩
  left_inv := by
    rintro ⟨(i|i),t⟩
    · let f : κ × Fin B → Slots (flag κ) B := fun x => ⟨.inl x.1,x.2⟩
      exact congrArg f (e.apply_symm_apply _)
    · exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin 1) _ _)
  right_inv := by
    rintro (i|i)
    · exact congrArg Sum.inl (e.symm_apply_apply _)
    · rfl

lemma duplex_buds (r ε t : ℝ) :
    (M.strip (M.duplex e r ε t)).submatrix (doubleSlots e) (doubleSlots e) =
      MatrixVolume.buds (MatrixVolume.counts (flag κ) B) (M.strip (M.target ε t r κ)) := by
  have h : M.inflate (M.box (M.fan e) (M.eye _)) 1 (M.target ε t r κ) =
      M.duplex e r ε t := M.inflate_target ..
  rw [← h]
  apply inflate_buds
  classical
  rintro ⟨(i|i),p⟩ (j|j) <;>
    simp [doubleSlots, ModeAlg.box, M.fan_apply, M.eye_apply, MatrixVolume.counts, flag]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet
