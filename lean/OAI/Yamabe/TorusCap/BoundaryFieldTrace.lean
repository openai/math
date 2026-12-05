module
public import OAI.Yamabe.TorusCap.BoundaryFieldTangential
public import OAI.Yamabe.Gauge.SobolevOrder
public import OAI.Yamabe.Boundary.TraceDef
public import OAI.Yamabe.Sobolev.Eval
public import OAI.Yamabe.Manifolds.ThreeTorus

namespace OAI

/-! The tangential trace space at the working bulk Sobolev order. -/

public noncomputable section
namespace Yamabe.TorusCap

open Yamabe Manifolds Gauge Sobolev OAI.Yamabe.Boundary
open scoped RealInnerProductSpace

def TangentialTrace : Type := Trace (gaugeOrder+1) TangentialFiber

namespace TangentialTrace

@[no_expose]
instance : NormedAddCommGroup TangentialTrace :=
  show NormedAddCommGroup (Trace (gaugeOrder+1) TangentialFiber) from inferInstance
@[no_expose]
instance : InnerProductSpace ℝ TangentialTrace :=
  show InnerProductSpace ℝ (Trace (gaugeOrder+1) TangentialFiber) from inferInstance
instance : CompleteSpace TangentialTrace :=
  show CompleteSpace (Trace (gaugeOrder+1) TangentialFiber) from inferInstance

def coeTrace : TangentialTrace ≃L[ℝ] Trace (gaugeOrder+1) TangentialFiber :=
  ContinuousLinearEquiv.refl ℝ _

@[simp] theorem norm_coeTrace (u : TangentialTrace) : ‖coeTrace u‖ = ‖u‖ := by rfl
@[simp] theorem inner_coeTrace (u v : TangentialTrace) :
    ⟪coeTrace u, coeTrace v⟫ = ⟪u, v⟫ := by rfl

theorem ord : (Fintype.card (Fin 3) : ℝ) / 2 < ((gaugeOrder+1 : ℕ) : ℝ) - 1/2 := by
  norm_num [gaugeOrder, baseOrder_eq]

/-- A trace as a pointwise function, by Fourier synthesis. -/
@[expose, coe] def toFun (u : TangentialTrace) : Tor3 → TangentialFiber := (coeTrace u).eval

instance : CoeFun TangentialTrace (fun _ => Tor3 → TangentialFiber) := ⟨toFun⟩

@[simp] theorem eval_coeTrace (u : TangentialTrace) : (coeTrace u).eval = ⇑u := by rfl
@[simp] theorem coeTrace_symm_apply (u) (y) : coeTrace.symm u y = u.eval y := by
  rw [← eval_coeTrace, coeTrace.apply_symm_apply]

@[ext] theorem ext {u v : TangentialTrace} (h : ∀ y, u y = v y) : u = v :=
  coeTrace.injective (Modes.eval_injective ord (funext h))

protected theorem continuous (u : TangentialTrace) : Continuous u :=
  (coeTrace u).continuous_eval ord

def toContinuous : TangentialTrace →L[ℝ] C(Tor3, TangentialFiber) :=
  Modes.toContinuous ord ∘L coeTrace.toContinuousLinearMap

@[simp] theorem toContinuous_apply (u : TangentialTrace) (y : Tor3) :
    toContinuous u y = u y := by simp [toContinuous]

def eval (y : Tor3) : TangentialTrace →L[ℝ] TangentialFiber :=
  ContinuousMap.evalCLM ℝ y ∘L toContinuous

@[simp] theorem eval_apply (y : Tor3) (u : TangentialTrace) : eval y u = u y := by simp [eval]

theorem continuous_uncurry :
    Continuous (fun p : TangentialTrace × Tor3 => p.1 p.2) := by
  simp_rw [← toContinuous_apply]
  exact (toContinuous.continuous.comp continuous_fst).eval continuous_snd

@[simp] theorem zero_apply (y : Tor3) : (0 : TangentialTrace) y = 0 := by
  simp_rw [← eval_apply, map_zero]
@[simp] theorem add_apply (u v : TangentialTrace) (y : Tor3) : (u + v) y = u y + v y := by
  simp_rw [← eval_apply, map_add]
@[simp] theorem sub_apply (u v : TangentialTrace) (y : Tor3) : (u - v) y = u y - v y := by
  simp_rw [← eval_apply, map_sub]
@[simp] theorem neg_apply (u : TangentialTrace) (y : Tor3) : (-u) y = -u y := by
  simp_rw [← eval_apply, map_neg]
@[simp] theorem smul_apply (c : ℝ) (u : TangentialTrace) (y : Tor3) : (c • u) y = c • u y := by
  simp_rw [← eval_apply, map_smul]
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (u : ι → TangentialTrace) (y : Tor3) :
    (∑ i ∈ s, u i) y = ∑ i ∈ s, u i y := by simp_rw [← eval_apply, map_sum]

-- Note Lean reads `P (u + v)` as `P (⇑u + ⇑v)` if `P`
-- expects a function. Write `P (u + v : TangentialTrace)` for the other form.
theorem coe_zero : ⇑(0 : TangentialTrace) = 0 := funext zero_apply
theorem coe_add (u v : TangentialTrace) : ⇑(u + v) = ⇑u + ⇑v := funext (add_apply u v)
theorem coe_sub (u v : TangentialTrace) : ⇑(u - v) = ⇑u - ⇑v := funext (sub_apply u v)
theorem coe_neg (u : TangentialTrace) : ⇑(-u) = -⇑u := funext (neg_apply u)
theorem coe_smul (c : ℝ) (u : TangentialTrace) : ⇑(c • u) = c • ⇑u := funext (smul_apply c u)

def const : TangentialFiber →L[ℝ] TangentialTrace :=
  coeTrace.symm.toContinuousLinearMap ∘L Modes.single 0

@[simp] theorem const_apply (w : TangentialFiber) (y : Tor3) : const w y = w := by
  simp only [const, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    coeTrace_symm_apply]
  rw [Modes.eval, synthesize, tsum_eq_single 0]
  · simp
  · intro n hn; simp [Modes.coef_single_of_ne hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mapTo (f : TangentialFiber →L[ℝ] E) : TangentialTrace →L[ℝ] Trace (gaugeOrder+1) E :=
  Modes.map f ∘L coeTrace.toContinuousLinearMap

def mapFrom (f : E →L[ℝ] TangentialFiber) : Trace (gaugeOrder+1) E →L[ℝ] TangentialTrace :=
  coeTrace.symm.toContinuousLinearMap ∘L Modes.map f

def map (f : TangentialFiber →L[ℝ] TangentialFiber) : TangentialTrace →L[ℝ] TangentialTrace :=
  coeTrace.symm.toContinuousLinearMap ∘L mapTo f

theorem mapTo_eq (f : TangentialFiber →L[ℝ] E) (u : TangentialTrace) :
    mapTo f u = Modes.map f (coeTrace u) := by rfl
theorem coeTrace_mapFrom (f : E →L[ℝ] TangentialFiber) (u) :
    coeTrace (mapFrom f u) = Modes.map f u := by simp [mapFrom]
theorem coeTrace_map (f : TangentialFiber →L[ℝ] TangentialFiber) (u) :
    coeTrace (map f u) = Modes.map f (coeTrace u) := by simp [map, mapTo_eq]

variable [FiniteDimensional ℝ E]

@[simp] theorem eval_mapTo (f : TangentialFiber →L[ℝ] E) (u) (y) :
    (mapTo f u).eval y = f (u y) := by
  simp [mapTo_eq, Modes.eval_map ord]
@[simp] theorem mapFrom_apply (f : E →L[ℝ] TangentialFiber) (u) (y) :
    mapFrom f u y = f (u.eval y) := by
  rw [← eval_coeTrace, coeTrace_mapFrom, Modes.eval_map ord]
@[simp] theorem map_apply (f : TangentialFiber →L[ℝ] TangentialFiber) (u) (y) :
    map f u y = f (u y) := by
  simp [map]

end TangentialTrace
end Yamabe.TorusCap

end

end OAI
