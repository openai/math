module
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import OAI.Yamabe.Monopole.GaugeAlgebra
public import OAI.Yamabe.Monopole.SpinorSpace

namespace OAI

/-! Tangential fields on the boundary in their pointwise trace representation. -/

public noncomputable section
namespace Yamabe.TorusCap

open Yamabe.Monopole
open scoped RealInnerProductSpace

/-- Tangential field fiber: three connection entries and spinor. -/
def TangentialFiber : Type := WithLp 2 (WithLp 2 (Fin 3 → GaugeAlgebra) × Spinor)

namespace TangentialFiber

@[no_expose]
instance : NormedAddCommGroup TangentialFiber :=
  show (NormedAddCommGroup (WithLp 2 (WithLp 2 (Fin 3 → GaugeAlgebra) × Spinor))) from inferInstance
@[no_expose]
instance : InnerProductSpace ℝ TangentialFiber :=
  show (InnerProductSpace ℝ (WithLp 2 (WithLp 2 (Fin 3 → GaugeAlgebra) × Spinor))) from inferInstance
instance : FiniteDimensional ℝ TangentialFiber :=
  show (FiniteDimensional ℝ (WithLp 2 (WithLp 2 (Fin 3 → GaugeAlgebra) × Spinor))) from inferInstance
instance : CompleteSpace TangentialFiber :=
  show (CompleteSpace (WithLp 2 (WithLp 2 (Fin 3 → GaugeAlgebra) × Spinor))) from inferInstance

def connection (w : TangentialFiber) : Fin 3 → GaugeAlgebra := (WithLp.ofLp w).1.ofLp
def spinor (w : TangentialFiber) : Spinor := (WithLp.ofLp w).2

def mk (a : Fin 3 → GaugeAlgebra) (v : Spinor) : TangentialFiber := WithLp.toLp 2 (WithLp.toLp 2 a, v)

@[simp] theorem a_mk (a : Fin 3 → GaugeAlgebra) (v : Spinor) : (mk a v).connection = a := by rfl
@[simp] theorem v_mk (a : Fin 3 → GaugeAlgebra) (v : Spinor) : (mk a v).spinor = v := by rfl

@[simp] theorem mk_eta (w : TangentialFiber) : mk w.connection w.spinor = w := by rfl

theorem ext {w w' : TangentialFiber} (ha : ∀ i, w.connection i = w'.connection i)
    (hv : w.spinor = w'.spinor) : w = w' :=
  congrArg₂ mk (funext ha) hv

def mkCLM : ((Fin 3 → GaugeAlgebra) × Spinor) ≃L[ℝ] TangentialFiber :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => mk x.1 x.2
    invFun := fun w => (w.connection, w.spinor)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

@[simp] theorem mkCLM_apply (x) : mkCLM x = mk x.1 x.2 := by rfl
@[simp] theorem mkCLM_symm_apply (w) : mkCLM.symm w = (w.connection, w.spinor) := by rfl

def aL : TangentialFiber →L[ℝ] (Fin 3 → GaugeAlgebra) :=
  ContinuousLinearMap.fst ℝ _ _ ∘L mkCLM.symm.toContinuousLinearMap

def vL : TangentialFiber →L[ℝ] Spinor :=
  ContinuousLinearMap.snd ℝ _ _ ∘L mkCLM.symm.toContinuousLinearMap

def connectionComponent (i : Fin 3) : TangentialFiber →L[ℝ] GaugeAlgebra :=
  ContinuousLinearMap.proj i ∘L aL

@[simp] theorem aL_apply (w) : aL w = w.connection := by rfl
@[simp] theorem vL_apply (w) : vL w = w.spinor := by rfl
@[simp] theorem connectionComponent_apply (i) (w) : connectionComponent i w = w.connection i := by rfl

/-- Insert one connection component. -/
def vec (i : Fin 3) : GaugeAlgebra →L[ℝ] TangentialFiber :=
  mkCLM.toContinuousLinearMap ∘L
   (ContinuousLinearMap.single ℝ (fun _ => GaugeAlgebra) i).prod 0

def spin : Spinor →L[ℝ] TangentialFiber :=
  mkCLM.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ _ _

@[simp] theorem a_vec (i) (b) : (vec i b).connection = Pi.single i b := by rfl
@[simp] theorem v_vec (i) (b) : (vec i b).spinor = 0 := by rfl

@[simp] theorem a_spin (v) : (spin v).connection = 0 := by rfl
@[simp] theorem v_spin (v) : (spin v).spinor = v := by rfl

@[simp] theorem a_zero : (0 : TangentialFiber).connection = 0 := by rfl
@[simp] theorem a_add (w w' : TangentialFiber) : (w + w').connection = w.connection + w'.connection := by rfl
@[simp] theorem a_sub (w w' : TangentialFiber) : (w - w').connection = w.connection - w'.connection := by rfl
@[simp] theorem a_neg (w : TangentialFiber) : (-w).connection = -w.connection := by rfl
@[simp] theorem a_smul (c : ℝ) (w : TangentialFiber) : (c • w).connection = c • w.connection := by rfl

@[simp] theorem a_sum {ι : Type*} (s : Finset ι) (w : ι → TangentialFiber) :
    (∑ i ∈ s, w i).connection = ∑ i ∈ s, (w i).connection := map_sum aL w s

@[simp] theorem v_zero : (0 : TangentialFiber).spinor = 0 := by rfl
@[simp] theorem v_add (w w' : TangentialFiber) : (w + w').spinor = w.spinor + w'.spinor := by rfl
@[simp] theorem v_sub (w w' : TangentialFiber) : (w - w').spinor = w.spinor - w'.spinor := by rfl
@[simp] theorem v_neg (w : TangentialFiber) : (-w).spinor = -w.spinor := by rfl
@[simp] theorem v_smul (c : ℝ) (w : TangentialFiber) : (c • w).spinor = c • w.spinor := by
  simpa only [vL_apply] using vL.map_smul c w

@[simp] theorem v_sum {ι : Type*} (s : Finset ι) (w : ι → TangentialFiber) :
    (∑ i ∈ s, w i).spinor = ∑ i ∈ s, (w i).spinor := map_sum vL w s

theorem sum_vec_add_spin (w : TangentialFiber) :
    ∑ i, vec i (w.connection i) + spin w.spinor = w := by
  apply ext
  · intro i
    simp [Finset.sum_apply, Pi.single_apply]
  · simp

theorem inner_eq (w w' : TangentialFiber) :
    ⟪w, w'⟫ = ∑ i, ⟪w.connection i, w'.connection i⟫ + ⟪w.spinor, w'.spinor⟫ := by rfl

theorem norm_sq_eq (w : TangentialFiber) :
    ‖w‖ ^ 2 = ∑ i, ‖w.connection i‖ ^ 2 + ‖w.spinor‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_eq w w

@[simp] theorem inner_vec_left (i) (b) (w) :
    ⟪vec i b, w⟫ = ⟪b, w.connection i⟫ := by
  simp only [inner_eq, a_vec, v_vec, inner_zero_left, add_zero]
  rw [Finset.sum_eq_single i] <;> simp +contextual

@[simp] theorem inner_vec_right (i) (b) (w) :
    ⟪w, vec i b⟫ = ⟪w.connection i, b⟫ := by rw [real_inner_comm, inner_vec_left, real_inner_comm]

@[simp] theorem inner_spin_left (v) (w) :
    ⟪spin v, w⟫ = ⟪v, w.spinor⟫ := by simp [inner_eq]

@[simp] theorem inner_spin_right (v) (w) :
    ⟪w, spin v⟫ = ⟪w.spinor, v⟫ := by simp [inner_eq]

end TangentialFiber
end Yamabe.TorusCap

end

end OAI
