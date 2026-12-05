module
public import OAI.Yamabe.Monopole.GaugeAlgebra
public import OAI.Yamabe.Monopole.SpinorBlocks
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import OAI.Yamabe.Monopole.ConfigurationBundles

namespace OAI

/-!
# Resolvent probe fields

Finite-dimensional space of one auxiliary field, and the space of
a tuple of fields. We hide the product and function Hilbert-space
implementations to offer cheap instances downstream.
-/

public noncomputable section

open Yamabe.Monopole

namespace Yamabe.Continuation.ResolventProbe

/-- Resolvent probe field space: adjoint plus positive matter. -/
def AuxiliaryFiber : Type := WithLp 2 (GaugeAlgebra × Spinor)

namespace AuxiliaryFiber

@[no_expose] instance : NormedAddCommGroup AuxiliaryFiber :=
  show (NormedAddCommGroup (WithLp 2 (GaugeAlgebra × Spinor))) from inferInstance

@[no_expose] instance : InnerProductSpace ℝ AuxiliaryFiber :=
  show (InnerProductSpace ℝ (WithLp 2 (GaugeAlgebra × Spinor))) from inferInstance

instance : FiniteDimensional ℝ AuxiliaryFiber :=
  show (FiniteDimensional ℝ (WithLp 2 (GaugeAlgebra × Spinor))) from inferInstance

instance : CompleteSpace AuxiliaryFiber := by infer_instance

def equiv : AuxiliaryFiber ≃L[ℝ] (GaugeAlgebra × Spinor) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ GaugeAlgebra Spinor

def ad : AuxiliaryFiber →L[ℝ] GaugeAlgebra :=
  ContinuousLinearMap.fst .. |>.comp equiv.toContinuousLinearMap

def pos : AuxiliaryFiber →L[ℝ] Spinor :=
  ContinuousLinearMap.snd .. |>.comp equiv.toContinuousLinearMap

def tri : AuxiliaryFiber →L[ℝ] Spinor := Spinor.tri.comp pos

theorem tri_apply (u : AuxiliaryFiber) : tri u = Spinor.tri (pos u) := by rfl

def mk (a : GaugeAlgebra) (v : Spinor) : AuxiliaryFiber :=
  equiv.symm (a, v)

@[simp] theorem ad_mk (a : GaugeAlgebra) (v : Spinor) : ad (mk a v) = a := by rfl

@[simp] theorem pos_mk (a : GaugeAlgebra) (v : Spinor) : pos (mk a v) = v := by rfl

@[simp] theorem mk_eta (u : AuxiliaryFiber) : mk (ad u) (pos u) = u := by rfl

@[simp] theorem equiv_apply (u : AuxiliaryFiber) : equiv u = (ad u, pos u) := by rfl

@[simp] theorem equiv_symm_apply (p : GaugeAlgebra × Spinor) : equiv.symm p = mk p.1 p.2 := by rfl

@[ext] theorem ext {u u' : AuxiliaryFiber} (ha : ad u = ad u') (hv : pos u = pos u') : u = u' := by
  rw [← mk_eta u, ← mk_eta u', ha, hv]

theorem norm_sq (u : AuxiliaryFiber) : ‖u‖^2 = ‖ad u‖^2 + ‖pos u‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 (α := GaugeAlgebra) (β := Spinor) u

end AuxiliaryFiber

/-- Hilbert space of finitely many probe fields. -/
def ProbeTuple (ι : Type) := PiLp 2 (fun _ : ι => AuxiliaryFiber)

namespace ProbeTuple

variable {ι : Type}

def get (v : ProbeTuple ι) (i : ι) : AuxiliaryFiber := WithLp.ofLp v i

instance : CoeFun (ProbeTuple ι) (fun _ => ι → AuxiliaryFiber) := ⟨get⟩

def mk (u : ι → AuxiliaryFiber) : ProbeTuple ι := WithLp.toLp 2 u

@[simp] theorem mk_apply (u : ι → AuxiliaryFiber) (i : ι) : mk u i = u i := by rfl

@[simp] theorem mk_eta (v : ProbeTuple ι) : mk v = v := by rfl

@[ext] theorem ext {v v' : ProbeTuple ι} (h : ∀ i, v i = v' i) : v = v' := by
  rw [← mk_eta v, ← mk_eta v', funext h]

variable [Fintype ι]

@[no_expose] instance : NormedAddCommGroup (ProbeTuple ι) :=
  show (NormedAddCommGroup (PiLp 2 (fun _ : ι => AuxiliaryFiber))) from inferInstance

@[no_expose] instance : InnerProductSpace ℝ (ProbeTuple ι) :=
  show (InnerProductSpace ℝ (PiLp 2 (fun _ : ι => AuxiliaryFiber))) from inferInstance

instance : FiniteDimensional ℝ (ProbeTuple ι) :=
  show (FiniteDimensional ℝ (PiLp 2 (fun _ : ι => AuxiliaryFiber))) from inferInstance

instance : CompleteSpace (ProbeTuple ι) := by infer_instance

@[simp] theorem zero_apply (i : ι) : (0 : ProbeTuple ι) i = 0 := by rfl

@[simp] theorem add_apply (v w : ProbeTuple ι) (i : ι) : (v+w) i = v i + w i := by rfl

@[simp] theorem neg_apply (v : ProbeTuple ι) (i : ι) : (-v) i = -v i := by rfl

@[simp] theorem sub_apply (v w : ProbeTuple ι) (i : ι) : (v-w) i = v i - w i := by rfl

@[simp] theorem smul_apply (r : ℝ) (v : ProbeTuple ι) (i : ι) : (r • v) i = r • v i := by rfl

def equiv : ProbeTuple ι ≃L[ℝ] (ι → AuxiliaryFiber) :=
  PiLp.continuousLinearEquiv 2 ℝ _

@[simp] theorem equiv_apply (v : ProbeTuple ι) : equiv v = v := by rfl

@[simp] theorem equiv_symm_apply (u : ι → AuxiliaryFiber) : equiv.symm u = mk u := by rfl

def proj (i : ι) : ProbeTuple ι →L[ℝ] AuxiliaryFiber :=
  PiLp.proj 2 _ i

@[simp] theorem proj_apply (i : ι) (v : ProbeTuple ι) : proj i v = v i := by rfl

theorem norm_sq (v : ProbeTuple ι) : ‖v‖^2 = ∑ i, ‖v i‖^2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ => AuxiliaryFiber) v

end ProbeTuple

end Yamabe.Continuation.ResolventProbe

end
end OAI

namespace OAI

/-!
# Auxiliary representations for probes
-/

@[expose] public section
noncomputable section

namespace Yamabe.Continuation.ResolventProbe
open Manifolds Monopole

/-- Adjoint plus positive matter. -/
def uRep : SpinGaugeGroup →G (AuxiliaryFiber ≃L[ℝ] AuxiliaryFiber) :=
  (SpinGaugeGroup.adGauge.prodGL SpinGaugeGroup.pos).conjGL AuxiliaryFiber.equiv.symm

/-- Tuple of probes. -/
def manyRep (ι : Type) [Fintype ι] : SpinGaugeGroup →G (ProbeTuple ι ≃L[ℝ] ProbeTuple ι) :=
  (SmoothGroupHom.piGL (fun _ : ι => uRep)).conjGL ProbeTuple.equiv.symm

/-- Input fields: self-dual curvature and positive matter.
(Same type as output fields but different representation.) -/
abbrev InputFiber := DualityComponents GaugeAlgebra × Spinor

abbrev inRep : SpinGaugeGroup →G (InputFiber ≃L[ℝ] InputFiber) :=
    SpinGaugeGroup.selfDual.prodGL SpinGaugeGroup.pos

abbrev outRep : SpinGaugeGroup →G (EquationFiber ≃L[ℝ] EquationFiber) := SpinGaugeGroup.out

abbrev finishRep (ι : Type) [Fintype ι] :
    SpinGaugeGroup →G ((Spinor × ProbeTuple ι) ≃L[ℝ] (Spinor × ProbeTuple ι)) :=
  SpinGaugeGroup.pos.prodGL (manyRep ι)

theorem uRep_apply (g : SpinGaugeGroup) (u : AuxiliaryFiber) :
    uRep g u = AuxiliaryFiber.mk (SpinGaugeGroup.adGauge g (AuxiliaryFiber.ad u)) (SpinGaugeGroup.pos g (AuxiliaryFiber.pos u)) := by
  change AuxiliaryFiber.equiv.symm (SpinGaugeGroup.adGauge g (AuxiliaryFiber.equiv u).1, SpinGaugeGroup.pos g (AuxiliaryFiber.equiv u).2) = _
  rw [AuxiliaryFiber.equiv_apply, AuxiliaryFiber.equiv_symm_apply]

@[simp] theorem ad_uRep (g : SpinGaugeGroup) (u : AuxiliaryFiber) :
    AuxiliaryFiber.ad (uRep g u) = SpinGaugeGroup.adGauge g (AuxiliaryFiber.ad u) := by
  rw [uRep_apply, AuxiliaryFiber.ad_mk]

@[simp] theorem pos_uRep (g : SpinGaugeGroup) (u : AuxiliaryFiber) :
    AuxiliaryFiber.pos (uRep g u) = SpinGaugeGroup.pos g (AuxiliaryFiber.pos u) := by
  rw [uRep_apply, AuxiliaryFiber.pos_mk]

theorem inRep_apply (g : SpinGaugeGroup) (v : InputFiber) :
    inRep g v = (SpinGaugeGroup.selfDual g v.1, SpinGaugeGroup.pos g v.2) := by rfl

variable {ι : Type} [Fintype ι]

@[simp] theorem manyRep_apply (g : SpinGaugeGroup) (v : ProbeTuple ι) (i : ι) :
    manyRep ι g v i = uRep g (v i) := by
  change ProbeTuple.equiv.symm (fun j => uRep g (ProbeTuple.equiv v j)) i = _
  rw [ProbeTuple.equiv_symm_apply, ProbeTuple.mk_apply, ProbeTuple.equiv_apply]

theorem finishRep_apply (g : SpinGaugeGroup) (v : Spinor × ProbeTuple ι) :
    finishRep ι g v = (SpinGaugeGroup.pos g v.1, manyRep ι g v.2) := by rfl

end Yamabe.Continuation.ResolventProbe

end

end

end OAI
