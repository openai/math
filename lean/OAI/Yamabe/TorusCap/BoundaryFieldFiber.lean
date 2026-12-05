module
public import OAI.Yamabe.TorusCap.BoundaryFieldTangential
public import OAI.Yamabe.Monopole.CliffordSymbol
public import OAI.Yamabe.Monopole.SpinorAct
public import OAI.Yamabe.Monopole.GaugeAd

namespace OAI

/-! Boundary symbol and infinitesimal adjoint. -/

public noncomputable section
namespace Yamabe.TorusCap.TangentialFiber

open Yamabe.Monopole

/-- Apply a fixed linear map on each connection coefficient, and
a fixed linear map on spinors. -/
def diag (A : GaugeAlgebra →L[ℝ] GaugeAlgebra) (V : Spinor →L[ℝ] Spinor) :
    TangentialFiber →L[ℝ] TangentialFiber :=
  mkCLM.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => A ∘L connectionComponent i).prod (V ∘L vL)

@[simp] theorem a_diag (A V w i) : (diag A V w).connection i = A (w.connection i) := by
  simp [diag]
@[simp] theorem v_diag (A V w) : (diag A V w).spinor = V w.spinor := by
  simp [diag]

def diagL : ((GaugeAlgebra →L[ℝ] GaugeAlgebra) × (Spinor →L[ℝ] Spinor)) →L[ℝ] TangentialFiber →L[ℝ] TangentialFiber :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => diag p.1 p.2
    map_add' := by
      intros; apply ContinuousLinearMap.ext; intro; apply ext <;> simp
    map_smul' := by
      intros; apply ContinuousLinearMap.ext; intro; apply ext <;> simp
  }

@[simp] theorem diagL_apply (p) : diagL p = diag p.1 p.2 := by rfl

/-- Infinitesimal gauge action on a fixed fiber. -/
def adjoint : GaugeAlgebra →L[ℝ] TangentialFiber →L[ℝ] TangentialFiber :=
  diagL ∘L GaugeAlgebra.bracket.prod Spinor.act

theorem adjoint_diag (b) : adjoint b = diag (GaugeAlgebra.bracket b)
    (Spinor.act b) := by simp [adjoint]

@[simp] theorem a_adjoint (b w i) : (adjoint b w).connection i = GaugeAlgebra.bracket b (w.connection i) := by
  simp [adjoint]

@[simp] theorem v_adjoint (b w) : (adjoint b w).spinor = Spinor.act b w.spinor := by
  simp [adjoint]

/-- Symbol of the boundary Hessian:
`e_i × -` on connections, Clifford multiplication on matter. -/
def sym (i : Fin 3) : TangentialFiber →L[ℝ] TangentialFiber :=
  vec (i+2) ∘L connectionComponent (i+1) - vec (i+1) ∘L connectionComponent (i+2) +
  spin ∘L Spinor.cliff (E4.basis i.succ) ∘L vL

theorem sym_apply (i w) :
    sym i w = vec (i+2) (w.connection (i+1)) - vec (i+1) (w.connection (i+2)) +
      spin (Spinor.cliff (E4.basis i.succ) w.spinor) := by
  simp [sym]

theorem a_sym (i w) :
    (sym i w).connection = Pi.single (i+2) (w.connection (i+1)) - Pi.single (i+1) (w.connection (i+2)) := by
  simp [sym_apply]

@[simp] theorem v_sym (i w) :
    (sym i w).spinor = Spinor.cliff (E4.basis i.succ) w.spinor := by
  simp [sym_apply]

end Yamabe.TorusCap.TangentialFiber

end

end OAI
