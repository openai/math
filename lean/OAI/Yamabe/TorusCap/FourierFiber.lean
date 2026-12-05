module
public import OAI.Yamabe.TorusCap.BoundaryFieldTangential

namespace OAI

/-!
# Boundary fields including the normal component

The fiber `BoundaryFiber` is the trace model for the augmented Dirac operator.
It splits orthogonally into the normal connection component and the
physical trace model `TangentialFiber` (connection's three tangential components and
spinor). We use an opaque wrapper, as for `TangentialFiber`.
-/

public noncomputable section
namespace Yamabe.TorusCap

open Yamabe.Monopole
open scoped RealInnerProductSpace

/-- Normal connection component and physical boundary field. -/
def BoundaryFiber : Type := WithLp 2 (GaugeAlgebra × TangentialFiber)

namespace BoundaryFiber

@[no_expose]
instance : NormedAddCommGroup BoundaryFiber :=
  show NormedAddCommGroup (WithLp 2 (GaugeAlgebra × TangentialFiber)) from inferInstance

@[no_expose]
instance : InnerProductSpace ℝ BoundaryFiber :=
  show InnerProductSpace ℝ (WithLp 2 (GaugeAlgebra × TangentialFiber)) from inferInstance

instance : FiniteDimensional ℝ BoundaryFiber :=
  show FiniteDimensional ℝ (WithLp 2 (GaugeAlgebra × TangentialFiber)) from inferInstance

instance : CompleteSpace BoundaryFiber :=
  show CompleteSpace (WithLp 2 (GaugeAlgebra × TangentialFiber)) from inferInstance

def mk (c : GaugeAlgebra) (w : TangentialFiber) : BoundaryFiber := WithLp.toLp 2 (c, w)
def normal (x : BoundaryFiber) : GaugeAlgebra := (WithLp.ofLp x).1
def tan (x : BoundaryFiber) : TangentialFiber := (WithLp.ofLp x).2

@[simp] lemma normal_mk (c : GaugeAlgebra) (w : TangentialFiber) : (mk c w).normal = c := (rfl)
@[simp] lemma tan_mk (c : GaugeAlgebra) (w : TangentialFiber) : (mk c w).tan = w := (rfl)
@[simp] lemma mk_eta (x : BoundaryFiber) : mk x.normal x.tan = x := (rfl)

lemma ext {x y : BoundaryFiber} (hn : x.normal = y.normal) (ht : x.tan = y.tan) : x = y :=
  congrArg₂ mk hn ht

def mkCLM : (GaugeAlgebra × TangentialFiber) ≃L[ℝ] BoundaryFiber :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => mk p.1 p.2
    invFun := fun x => (x.normal, x.tan)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def normalL : BoundaryFiber →L[ℝ] GaugeAlgebra :=
  ContinuousLinearMap.fst ℝ _ _ ∘L mkCLM.symm.toContinuousLinearMap

def tanL : BoundaryFiber →L[ℝ] TangentialFiber :=
  ContinuousLinearMap.snd ℝ _ _ ∘L mkCLM.symm.toContinuousLinearMap

def ofNormal : GaugeAlgebra →L[ℝ] BoundaryFiber :=
  mkCLM.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℝ _ _

def ofTan : TangentialFiber →L[ℝ] BoundaryFiber :=
  mkCLM.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ _ _

/-- Negate the normal component only. -/
def reflect : BoundaryFiber →L[ℝ] BoundaryFiber :=
  mkCLM.toContinuousLinearMap ∘L (-normalL).prod tanL

@[simp] lemma mkCLM_apply (p) : mkCLM p = mk p.1 p.2 := (rfl)
@[simp] lemma mkCLM_symm_apply (x) : mkCLM.symm x = (x.normal, x.tan) := (rfl)
@[simp] lemma normalL_apply (x) : normalL x = x.normal := (rfl)
@[simp] lemma tanL_apply (x) : tanL x = x.tan := (rfl)
@[simp] lemma normal_ofNormal (c) : (ofNormal c).normal = c := (rfl)
@[simp] lemma normal_ofTan (w) : (ofTan w).normal = 0 := (rfl)
@[simp] lemma tan_ofNormal (c) : (ofNormal c).tan = 0 := (rfl)
@[simp] lemma tan_ofTan (w) : (ofTan w).tan = w := (rfl)
@[simp] lemma normal_reflect (x) : (reflect x).normal = -x.normal := (rfl)
@[simp] lemma tan_reflect (x) : (reflect x).tan = x.tan := (rfl)

@[simp] lemma normal_zero : (0 : BoundaryFiber).normal = 0 := (rfl)
@[simp] lemma normal_add (x y : BoundaryFiber) : (x + y).normal = x.normal + y.normal := (rfl)
@[simp] lemma normal_sub (x y : BoundaryFiber) : (x - y).normal = x.normal - y.normal := (rfl)
@[simp] lemma normal_neg (x : BoundaryFiber) : (-x).normal = -x.normal := (rfl)
@[simp] lemma normal_smul (a : ℝ) (x : BoundaryFiber) : (a • x).normal = a • x.normal := (rfl)
@[simp] lemma normal_sum {ι : Type*} (s : Finset ι) (f : ι → BoundaryFiber) :
    (∑ i ∈ s, f i).normal = ∑ i ∈ s, (f i).normal :=
  map_sum normalL f s

@[simp] lemma tan_zero : (0 : BoundaryFiber).tan = 0 := (rfl)
@[simp] lemma tan_add (x y : BoundaryFiber) : (x + y).tan = x.tan + y.tan := (rfl)
@[simp] lemma tan_sub (x y : BoundaryFiber) : (x - y).tan = x.tan - y.tan := (rfl)
@[simp] lemma tan_neg (x : BoundaryFiber) : (-x).tan = -x.tan := (rfl)
@[simp] lemma tan_smul (a : ℝ) (x : BoundaryFiber) : (a • x).tan = a • x.tan := (rfl)
@[simp] lemma tan_sum {ι : Type*} (s : Finset ι) (f : ι → BoundaryFiber) :
    (∑ i ∈ s, f i).tan = ∑ i ∈ s, (f i).tan :=
  map_sum tanL f s

lemma split (x : BoundaryFiber) : ofNormal x.normal + ofTan x.tan = x := by
  exact ext (by simp) (by simp)

@[simp] lemma reflect_reflect (x) : reflect (reflect x) = x :=
  ext (by simp) (by simp)

@[simp] lemma reflect_ofNormal (c) : reflect (ofNormal c) = -ofNormal c :=
  ext (by simp) (by simp)

@[simp] lemma reflect_ofTan (w) : reflect (ofTan w) = ofTan w :=
  ext (by simp) (by simp)

lemma inner_def (x y : BoundaryFiber) :
    ⟪x, y⟫ = ⟪x.normal, y.normal⟫ + ⟪x.tan, y.tan⟫ := (rfl)

lemma norm_sq_eq (x : BoundaryFiber) :
    ‖x‖ ^ 2 = ‖x.normal‖ ^ 2 + ‖x.tan‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_def x x

@[simp] lemma inner_ofNormal_left (z) (x : BoundaryFiber) :
    ⟪ofNormal z, x⟫ = ⟪z, x.normal⟫ := by simp [inner_def]

@[simp] lemma inner_ofNormal_right (z) (x : BoundaryFiber) :
    ⟪x, ofNormal z⟫ = ⟪x.normal, z⟫ := by simp [inner_def]

@[simp] lemma norm_ofNormal (z) : ‖ofNormal z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [norm_sq_eq]

@[simp] lemma inner_ofTan_left (z) (x : BoundaryFiber) :
    ⟪ofTan z, x⟫ = ⟪z, x.tan⟫ := by simp [inner_def]

@[simp] lemma inner_ofTan_right (z) (x : BoundaryFiber) :
    ⟪x, ofTan z⟫ = ⟪x.tan, z⟫ := by simp [inner_def]

@[simp] lemma norm_ofTan (z) : ‖ofTan z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [norm_sq_eq]

lemma norm_normal_le (x : BoundaryFiber) : ‖x.normal‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma norm_tan_le (x : BoundaryFiber) : ‖x.tan‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

end BoundaryFiber

end Yamabe.TorusCap

end

end OAI
