module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.LieTarget
public import OAI.NumberTheory.Langlands.LatticeModifications.Rep.Hypersurface

/-!
# Eye criterion: prescribed W entries, independent on the tangent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix Rep Filter _root_.Topology Module Function
open scoped Matrix.Norms.Operator ContDiff

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)


private lemma dim : finrank ℝ S.LieBox = S.g + 1 := by
  have e : finrank ℝ (Arch F) = finrank ℚ F := by
    rw [finrank_eq_card_basis ((realPlaceFamily F).basis (Rep.basis F)), Fintype.card_fin]
  change finrank ℝ (Matrix _ _ (Arch F)) = _
  rw [finrank_matrix, e, Fintype.card_fin, ← sq]
  have := S.g_pos
  unfold g at *
  omega

variable (src dst : Fin S.g → S.Main)

/-- Read prescribed entries (source = column, destination = row). -/
def gaze : Matrix S.Main S.Main ℝ →L[ℝ] (Fin S.g → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => x (dst i) (src i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Ambient defining functions for the energy surface and the chosen coordinates. -/
def retina (x : S.LieBox) : ℝ × (Fin S.g → ℝ) :=
  (S.energy x - S.energy 1, S.gaze src dst (S.ambientW x - 1))

/-- The requested entries are independent on the tangent to the energy surface. -/
def Sees : Prop := Surjective (fderiv ℝ (S.retina src dst) 1)

def imageW (o : Offset S.n F) := S.gaze src dst ((S.offsetW o).val - 1)

private lemma derivative :
    fderiv ℝ (S.retina src dst) 1 =
      (fderiv ℝ S.energy 1).prod ((S.gaze src dst).comp (fderiv ℝ S.ambientW 1)) := by
  apply HasFDerivAt.fderiv
  exact (((S.energy_smooth 1).differentiable one_ne_zero 1).hasFDerivAt.sub_const _).prodMk
    ((S.gaze src dst).hasFDerivAt.comp 1
      ((S.smoothW.differentiableAt (by decide)).hasFDerivAt.sub_const _))

private lemma energy_regular : (fderiv ℝ S.energy 1).toLinearMap ≠ 0 := by
  obtain ⟨D, h, d⟩ := S.regular_energy
  rw [h.hasFDerivAt.fderiv]
  exact fun hz => d (by ext x; exact DFunLike.congr_fun hz x)

lemma surface : Slice S.rawLie 1 (S.retina src dst) (S.imageW src dst) where
  embedding := S.rawLie_embed
  smooth := by
    rw [rawLie_one]
    exact ((S.energy_smooth _).contDiffAt.sub contDiffAt_const).prodMk
      ((S.gaze src dst).contDiff.contDiffAt.comp 1 (S.smoothW.sub contDiffAt_const))
  zero := by simp [imageW]
  model o := by rw [retina, energy_rawLie, sub_self, ambientW_rawLie]; rfl
  onto := by
    rw [rawLie_one]
    exact S.energy_range.mono fun _ e h => e (sub_eq_zero.mp h)
  regular := by
    rw [rawLie_one]
    change Surjective (fun x => (fderiv ℝ (S.retina src dst) 1 x).1)
    rw [derivative]
    exact LinearMap.surjective_of_ne_zero S.energy_regular
  dim := by rw [S.dim]; simp [add_comm]

private lemma ambient_regular : Injective (fderiv ℝ S.ambientW 1) := by
  obtain ⟨L, h⟩ := S.recoverW
  have d := L.hasFDerivAt.comp 1 (S.smoothW.differentiableAt (by decide)).hasFDerivAt
  rw [h.id] at d
  exact LeftInverse.injective (g := L)
    (fun x => DFunLike.congr_fun (d.unique (hasFDerivAt_id _)) x)

/-- Independent entries exist: extend the energy differential to a basis of
the ambient dual by entry differentials. These separate since ambientW even
has linear left inverse. -/
lemma sees_some : ∃ src dst, S.Sees src dst := by
  let D := fderiv ℝ S.ambientW 1
  let l (i : S.Main × S.Main) : S.LieBox →ₗ[ℝ] ℝ :=
    { toFun := fun x => D x i.2 i.1
      map_add' := by simp
      map_smul' := by simp }
  have hl (x) (h : ∀ i, l i x = 0) : x = 0 := by
    apply S.ambient_regular
    rw [map_zero]
    exact Matrix.ext fun i j => h (j, i)
  obtain ⟨j, hj⟩ := choose_coords l hl _ S.energy_regular S.g (by rw [S.dim]; omega)
  refine ⟨fun i => (j i).1, fun i => (j i).2, ?_⟩
  rw [Sees, derivative]
  exact hj

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
