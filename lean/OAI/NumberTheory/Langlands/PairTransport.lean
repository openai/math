module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine
public import OAI.NumberTheory.Langlands.Calibration.ProbeOps
public import OAI.NumberTheory.Langlands.TFun.Coeff

/-!
# Changing spark coefficients by HC
-/

public section

namespace OAI.NumberTheory.Langlands

open Calibration Law _root_.CategoryTheory

variable {C : TriCat.{0}} {A B : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  [TensorMeasured A] [Calc] [Tensor B] [Abel B] [Measured B]
  {S : ActionA C.ac A} {T : ActionA C.ac B} {P : Price C} {w : C → ℝ}
  {j : TFun A B}

theorem Calibration.Probe.hc (h : Probe (T.restrict j) w) (k : j.HC) :
    Probe T w := by
  obtain ⟨L, a⟩ := h.exists_witness
  have s := a.compatible.realizable.respectsSplit
  refine ⟨h.bounded, internal T L.rk, k a.compatible, ?_,
    fun X => (s.rk_internal T _).trans (a.mass X)⟩
  intro _ _ _ _ _ t
  simp only [TLaw.mass, s.rk_internal]
  exact a.cohom t

namespace LatticeModifications.Pair

theorem Spark.hc (h : Spark (T.restrict j) P w) (k : j.HC) :
    Spark T P w := by
  obtain ⟨_, a, b⟩ := h.probe
  exact ⟨h.charge, h.bound, _, a.hc k, b⟩

theorem Spark.slide {R : ActionA C.ac A} (h : Spark S P w) (m : R.Slide S (AF.id _)) :
    Spark R P w := by
  obtain ⟨_, a, b⟩ := h.probe
  exact ⟨h.charge, h.bound, _, a.pull (TriCat.exact_id C) m, b⟩

end LatticeModifications.Pair
end OAI.NumberTheory.Langlands
