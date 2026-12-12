module

public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Weights

/-!
# Splitting the weights via a diagonal operator

Given exhaustiveness, being a direct sum of pure systems is
equivalent to the action of (2,2) being a system endomorphism.
Thus semipurity is stable under tensor-generation inside a category
with exhaustiveness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MatrixApprox Function
open scoped ComplexOrder

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n}
variable {h : HT → I} {w : ℤ}

def diagTwo : HT :=
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  (t, t)

variable (K) in
lemma tensorClosed_isHom_T (i : I) :
    Pred.TensorClosed (K := K) (fun _ _ _ X => X.IsHom X (X.T i).val) where
  unit := (unit K I).isHom_id
  sum _ _ _ _ _ _ _ _ hx hy := hx.sum hy
  tens _ _ _ _ _ _ _ _ hx hy := hx.tens hy
  dual _ _ _ _ hx := hx.inv.dual
  subquotient := by
    rintro _ _ _ _ _ _ X Y hx ⟨_, Z, _, _, hf, hi, hg, hs⟩
    have hz : Z.IsHom Z (Z.T i).val := by
      apply hf.cancel_left hi
      rw [hf.comm i]
      exact hx.comp hf
    apply hg.cancel_right hs
    rw [← hg.comm i]
    exact hg.comp hz

private lemma isHom_two_zpow_smul (X : RSys K I n) (w : ℤ) :
    X.IsHom X (((2 : ℂ) ^ w) • 1) := by
  simpa only [← Rat.cast_ofNat (α := ℂ), ← Rat.cast_zpow, Rat.cast_smul_eq_qsmul]
    using X.isHom_id.smul ((2 : ℚ) ^ w)

lemma PureWeight.isHom_diagTwo (hx : X.PureWeight h w) :
    X.IsHom X (X.T (h diagTwo)).val := by
  unfold diagTwo
  dsimp only
  rw [hx, gl_smul_val, Units.val_one, Units.val_zpow_eq_zpow_val]
  exact isHom_two_zpow_smul X w

lemma Semipure.isHom_diagTwo (hx : X.Semipure h) :
    X.IsHom X (X.T (h diagTwo)).val := by
  obtain ⟨_, _, _, he, hx⟩ := hx
  have H := tensorClosed_isHom_T K (h diagTwo)
  exact H.subquotient (H.iSum fun i => (hx i).choose_spec.isHom_diagTwo) he.subquotient

private lemma action_diagTwo {i} {v} (hv : v ∈ X.hodgePiece h i) :
    (X.T (h diagTwo)).val *ᵥ v = ((2 : ℂ) ^ (i.1 + i.2)) • v := by
  rw [mem_hodgePiece.mp hv, hodgeChar_apply, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  rfl

private lemma two_zpow_inj : Injective (fun w : ℤ => (2 : ℂ) ^ w) :=
  (zpow_right_strictMono₀ one_lt_two).injective

lemma Exhausts.pure_of_diagTwo (hx : X.Exhausts h)
    (hw : ∀ v, (X.T (h diagTwo)).val *ᵥ v = ((2 : ℂ) ^ w) • v) :
    X.PureWeight h w := by
  rw [pureWeight_iff_mulVec]
  intro z v
  induction v using Groups.Exhausts.induction hx with
  | add x y hx hy => rw [mulVec_add, hx, hy, smul_add]
  | mem i v hv =>
    change v ∈ X.hodgePiece h i at hv
    by_cases hz : v = 0
    · rw [hz, mulVec_zero, smul_zero]
    have e : w = i.1 + i.2 := two_zpow_inj (smul_left_injective ℂ hz
      ((hw v).symm.trans (action_diagTwo hv)))
    rw [e, mem_hodgePiece.mp hv, hodgeChar_apply, zpow_add₀ z.ne_zero]

lemma isomorphic_iSum_of_internal {ι : Type} [DecidableEq ι] [Fintype ι] {m : ι → Type}
    [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)] {Z : ∀ i, RSys K I (m i)}
    {f : ∀ i, Matrix n (m i) ℂ} (hf : ∀ i, (Z i).IsHom X (f i))
    (hi : ∀ i, Injective (f i).mulVec)
    (hd : DirectSum.IsInternal (fun i => (f i).mulVecLin.range)) :
    X.Isomorphic (iSum Z) := by
  have hs : Surjective (blockCols f).mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hd.submodule_iSup_eq_top]
    refine iSup_le fun i => ?_
    rw [← blockCols_blockIn f i, mat_range_mul]
    rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  refine ((isHom_blockCols_iff.mpr hf).isomorphic
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs, hs⟩).symm
  let := DirectSum.IsInternal.chooseDecomposition _ hd
  rw [Module.finrank_pi, Fintype.card_sigma, (DirectSum.decomposeLinearEquiv
    (fun i => (f i).mulVecLin.range)).finrank_eq, Module.finrank_directSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.finrank_range_of_inj (show Injective (f i).mulVecLin from hi i),
    Module.finrank_pi]

lemma Exhausts.semipure_iff (hx : X.Exhausts h) :
    X.Semipure h ↔ X.IsHom X (X.T (h diagTwo)).val := by
  refine ⟨Semipure.isHom_diagTwo, fun hd => ?_⟩
  let t := (X.T (h diagTwo)).val
  let U (w : ℤ) := Module.End.eigenspace t.mulVecLin (2 ^ w)
  have hsub (w : ℤ) : X.IsSub (U w) := by
    have e : U w = (t - (2 : ℂ) ^ w • (1 : Matrix n n ℂ)).mulVecLin.ker := by
      ext v
      rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply,
        sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    rw [e]
    exact (hd.sub (isHom_two_zpow_smul _ _)).ker
  have hfin := (finite_hodgeSpace (X.T ∘ h)).image (fun i => i.1 + i.2)
  let S := hfin.toFinset
  choose a Z f hf hi hr using fun w : S => (hsub w).exists_mono
  refine ⟨.of S, a, Z, isomorphic_iSum_of_internal hf hi ?_, fun w => ⟨w, ?_⟩⟩
  · rw [funext hr]
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((Module.End.eigenspaces_iSupIndep _).comp (two_zpow_inj.comp Subtype.val_injective))
      (top_unique (hx.ge.trans (iSup_le fun i => ?_)))
    change X.hodgePiece h i ≤ _
    by_cases hzero : X.hodgePiece h i = ⊥
    · exact hzero.trans_le bot_le
    have hs : i.1 + i.2 ∈ S := hfin.mem_toFinset.mpr ⟨i, hzero, rfl⟩
    exact le_iSup_of_le ⟨_, hs⟩ (fun _ hv =>
      Module.End.mem_eigenspace_iff.mpr (action_diagTwo hv))
  · refine (hx.of_mono (hf w) (hi w)).pure_of_diagTwo fun v => hi w ?_
    rw [mulVec_mulVec, (hf w).comm, ← mulVec_mulVec, mulVec_smul]
    have hv : f w *ᵥ v ∈ U w := (hr w).le ⟨v, rfl⟩
    exact Module.End.mem_eigenspace_iff.mp hv

lemma Pred.TensorClosed.purePart {p : Pred K I} (hp : p.TensorClosed)
    (hx : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃X : RSys K I a⦄, p X → X.Exhausts h) :
    TensorClosed (p.purePart h) := by
  have eq : p.purePart h = p ⊓ (fun _ _ _ X => X.IsHom X (X.T (h diagTwo)).val) := by
    apply le_antisymm
    · exact fun _ _ _ _ hX => ⟨hX.1, hX.2.isHom_diagTwo⟩
    · exact fun _ _ _ _ hX => ⟨hX.1, (hx hX.1).semipure_iff.mpr hX.2⟩
  rw [eq]
  exact hp.inf (tensorClosed_isHom_T K _)

end OAI.NumberTheory.Transcendence.Groups.RSys
