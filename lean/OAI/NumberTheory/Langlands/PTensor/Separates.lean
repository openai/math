module

public import OAI.NumberTheory.Langlands.PTensor.FiniteSlice
public import OAI.NumberTheory.Langlands.PTensor.Monoidal
import OAI.NumberTheory.Langlands.PTensor.Separation
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Separation via tensor factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PTensor

variable {𝕜 E F G : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

section

variable [CompleteSpace E]

/-- Slice on right, bundled also in the dual argument. -/
def rightSlice : (F →L[𝕜] 𝕜) →L[𝕜] E ⊗π[𝕜] F →L[𝕜] E :=
  leftSlice.bilinearComp (.id _ _)
    (comm 𝕜 E F).toContinuousLinearEquiv.toContinuousLinearMap

lemma rightSlice_apply (l : F →L[𝕜] 𝕜) (t : E ⊗π[𝕜] F) :
    rightSlice l t = leftSlice l (comm 𝕜 E F t) := rfl

@[simp] lemma rightSlice_tmul (l : F →L[𝕜] 𝕜) (x : E) (y : F) :
    rightSlice l (x ⊗πₜ[𝕜] y) = l y • x := by rw [rightSlice_apply,comm_tmul,leftSlice_tmul]

lemma rightSlice_map [CompleteSpace G]
    {W : Type} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (l : W →L[𝕜] 𝕜) (f : E →L[𝕜] G) (g : F →L[𝕜] W) (t) :
    rightSlice l (map f g t) = f (rightSlice (l.comp g) t) := by
  rw [rightSlice_apply,rightSlice_apply,comm_map,leftSlice_map]

lemma slice_commute [CompleteSpace F] (k : E →L[𝕜] 𝕜) (l : F →L[𝕜] 𝕜) (t : E ⊗π[𝕜] F) :
    k (rightSlice l t) = l (leftSlice k t) := by
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp [mul_comm]
  | add _ _ hx hy => simp [hx,hy]

end

variable (𝕜 E) in
/-- Left slices separate tensors against every right factor. -/
def Separates : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {s t : E ⊗π[𝕜] F}, (∀ k, leftSlice k s = leftSlice k t) → s = t

lemma Separates.right [CompleteSpace E] [CompleteSpace F] (h : Separates 𝕜 E)
    {s t : E ⊗π[𝕜] F} (he : ∀ l, rightSlice l s = rightSlice l t) : s = t :=
  h fun k => (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun l => by
    rw [← slice_commute, ← slice_commute, he]

lemma separates_hilbert {V : Type} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V] :
    Separates 𝕜 V := by
  intro F _ _ _ s t h
  apply (comm 𝕜 V F).injective
  have h' (k : V →L[𝕜] 𝕜) (t : V ⊗π[𝕜] F) :
      slice k (comm 𝕜 V F t) = leftSlice k t := by
    induction t with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | tmul => simp
    | add _ _ hx hy => simp [hx,hy]
  exact slice_ext fun _ => by rw [h',h',h]

lemma leftSlice_assoc [CompleteSpace G]
    (k : E →L[𝕜] 𝕜) (l : F →L[𝕜] 𝕜) (t : E ⊗π[𝕜] F ⊗π[𝕜] G) :
    leftSlice l (leftSlice k (assoc 𝕜 E F G t)) =
      leftSlice (lift (k.smulRight l)) t := by
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul t z =>
    induction t with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | tmul => simp [smul_smul]

lemma Separates.tensor (h : Separates 𝕜 E) (h' : Separates 𝕜 F) :
    Separates 𝕜 (E ⊗π[𝕜] F) := by
  intro G _ _ _ s t he
  apply (assoc 𝕜 E F G).injective
  exact h fun k => h' fun l => by rw [leftSlice_assoc,leftSlice_assoc,he]

lemma separates_finite [FiniteDimensional 𝕜 E] : Separates 𝕜 E := by
  intro F _ _ _ s t h
  exact leftSlice_ext h

lemma Separates.retract (h : Separates 𝕜 E)
    (i : F →L[𝕜] E) (p : E →L[𝕜] F) (he : p.comp i = .id _ _) :
    Separates 𝕜 F := by
  intro G _ _ _ s t hs
  let j := ContinuousLinearMap.id 𝕜 G
  have : map i j s = map i j t :=
    h fun k => by rw [leftSlice_map,leftSlice_map,hs]
  have : (map p j).comp (map i j) s = (map p j).comp (map i j) t :=
    congrArg (map p j) this
  rw [← map_comp,he,show j.comp j = .id _ _ from rfl,map_id] at this
  exact this

lemma Separates.congr (h : Separates 𝕜 E) (e : E ≃L[𝕜] F) :
    Separates 𝕜 F :=
  h.retract e.symm.toContinuousLinearMap e.toContinuousLinearMap
    (ContinuousLinearMap.ext fun _ => e.apply_symm_apply _)

end OAI.NumberTheory.Langlands.PTensor
