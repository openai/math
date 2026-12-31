module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Sides


/-!
# Wired entries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build

open Classical Sum ModeAlg MatrixVolume

variable {M : ModeAlg} {ι κ : Type}

def layer : ι × Sides M ≃ M.Layers ι where
  toFun
    | (i,inl j) => (inl i,j)
    | (i,inr j) => (inr i,j)
  invFun
    | (inl i,j) => (i,inl j)
    | (inr i,j) => (i,inr j)
  left_inv := by rintro ⟨_,_|_⟩ <;> rfl
  right_inv := by rintro ⟨_|_,_⟩ <;> rfl

@[simp] lemma layer_l (i : ι) (j : Fin M.mass) :
    layer (M := M) (i,inl j) = (inl i,j) := rfl
@[simp] lemma layer_r (i : ι) (j : Fin M.mass) :
    layer (M := M) (i,inr j) = (inr i,j) := rfl

lemma active_eq (f : ι ↪ κ) (k i) (j : Sides M) :
    M.active f k (layer (i,j)) = if k = f i then lead j • 1 else 0 := by
  cases j <;> simp [active, ModeAlg.entry, ofCols, basis, lead]

variable (σ : Equiv.Perm ι) (u : ℝ)

private lemma same (i) (j k : Sides M) :
    M.wire σ (layer (i,j)).1 (layer (i,k)).1 = linkLocal j k • 1 := by
  cases j <;> cases k <;> simp [wire,coupling,linkLocal]

lemma wired_off {x y : ι × Sides M} (n : x ≠ y) :
    M.wired σ u (layer x) (layer y) =
      if x.1 = y.1 then linkLocal x.2 y.2 • 1
      else if σ x.1 = y.1 then linkRemote x.2 y.2 • 1 else 0 := by
  have l := layer.injective.ne n
  simp [wired,halfPass,l]
  obtain ⟨i,j⟩ := x
  obtain ⟨b,k⟩ := y
  dsimp only
  by_cases e : i = b
  · subst b; rw [ite_eq_left rfl,same]
  cases j <;> cases k <;> simp [wire,coupling,e,linkRemote]

/-- Effective width in a wired cell. -/
def desired (i : ι) (j : Sides M) :=
  M.a * linkLocal j j + (if σ i = i then M.a * u * (1 - lead j) else 0)

lemma wired_center (i) (j : Sides M) :
    M.wired σ u (layer (i,j)) (layer (i,j)) =
      1 + ((desired σ u i j - 1) / M.a) • 1 := by
  let z := if σ i = i then (1 - lead j) else 0
  have h : M.halfPass σ (layer (i,j)) (layer (i,j)) = z • 1 := by
    by_cases e : σ i = i <;> cases j <;> simp [halfPass,z,lead,e]
  simp only [wired, Matrix.add_apply, Matrix.submatrix_apply, same, Matrix.smul_apply,
    Matrix.one_apply_eq, h]
  have q : (desired σ u i j - 1) / M.a = linkLocal j j + u*z - M.a⁻¹ := by
    dsimp [desired,z]
    split <;> field_simp [M.a_pos.ne']
    ring
  rw [q]
  module

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
