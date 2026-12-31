module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Definite

/-! Trace bound (§13). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Forms CategoryTheory Filter Topology
open scoped RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

namespace Disk

open Analysis.Langlands

variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : Stand n H}
  {k : Type} [Field k] [Points k]

@[no_expose] def slice (D : Disk k S) (i) : D.V →L[ℝ] (D.fee i).q.H :=
  D.Q.map _ LinearMap.id

@[no_expose] def trace (D : Disk k S) (i : Fin n) : PSquare ℝ D.V →L[ℝ] ℝ :=
  PSquare.lift (innerSL ℝ) ∘L PSquare.map (D.slice i)

def cost (D : Disk k S) : Seminorm ℝ (Tens n H) :=
  (gamma D.a).comp (PSquare.map D.j).toLinearMap

theorem cost_eq (D : Disk k S) (t) : D.cost t = gamma D.a (PSquare.map D.j t) := rfl

namespace Valid

variable {D : Disk k S} [Points.HeightAPI k] (h : D.Valid)
include h

theorem slice_of (i p) : D.slice i (D.Q.of p) = (D.fee i).q.of p := by
  refine D.Q.map_of _ (f := LinearMap.id) (C := 1) ?_ p
  intro x
  rw [one_mul, LinearMap.id_apply, RatPSD.norm, RatPSD.norm, ← h.sum_q]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ => (D.fee i).q.nonneg x) (Finset.mem_univ i))

theorem slice_sum (p : D.V) : ∑ i, ‖D.slice i p‖ ^ 2 = ‖p‖ ^ 2 := by
  refine D.Q.denseRange_of.induction_on p (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  simp_rw [h.slice_of, RatPSD.norm_of_sq, h.sum_q]

theorem slice_bound (i) (p : D.V) : ‖D.project p i‖ ^ 2 ≤ ‖D.slice i p‖ ^ 2 := by
  refine D.Q.denseRange_of.induction_on p (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [h.project_of, h.slice_of, RatPSD.norm_of_sq]
  exact h.bound i x

theorem slice_definite (i) {u p} (hp : D.Definite u p) :
    ‖D.slice i p‖ ^ 2 = ‖u i‖ ^ 2 := by
  have s : ∑ j, ‖D.project p j‖ ^ 2 = ∑ j, ‖D.slice j p‖ ^ 2 := by
    rw [← PiLp.norm_sq_eq_of_L2, hp.vec, LinearIsometry.norm_map, h.slice_sum, hp.norm]
  rw [← (Finset.sum_eq_sum_iff_of_le (fun j _ => h.slice_bound j p)).mp s i (Finset.mem_univ _),
    hp.vec]
  exact congrArg (· ^ 2) ((S.I i).norm_map _)

theorem trace_ordinary (i x d) (hd : Phi.SquareLift x d) :
    D.trace i (intoSquare D.Q x) = D.fee i d := by
  rw [← Phi.SquareLift.q hd h.many]
  clear hd
  induction x using Square.induction_on with
  | zero => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | mul p q =>
    rw [trace, ContinuousLinearMap.comp_apply, intoSquare_mul, PSquare.map_mul,
      h.slice_of, h.slice_of, PSquare.lift_mul, Square.lift_mul]
    · exact RatPSD.inner_of ..
    · exact RatPSD.comm _
    · exact fun x y => real_inner_comm y x

theorem trace_le (z) : ∑ i, |D.trace i z| ≤ gamma D.a z := by
  refine (intoSquare_dense D.Q).induction_on z
    (isClosed_le (by fun_prop) (continuous_gamma D.a h.many)) ?_
  intro x
  apply ((gamma_spec D.a h.many).ordinary x).2
  rintro _ ⟨d,hd,rfl⟩
  rw [h.price]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [h.trace_ordinary i _ _ hd]
  exact abs_le'.mpr ⟨(D.fee i).mono (le_abs_self _),
    by rw [← map_neg]; exact (D.fee i).mono (neg_le_abs _)⟩

theorem cost_le (t) : D.cost t ≤ ‖t‖ := by
  refine ((gamma_spec D.a h.many).norm _).trans (((PSquare.map D.j).le_opNorm t).trans ?_)
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((PSquare.norm_map_le D.j).trans (pow_le_one₀ (norm_nonneg _) h.j_le))

variable [CompleteSpace H]

theorem trace_j (a : D.Anchored) (Q : QuatStr H) (i t) :
    D.trace i (PSquare.map D.j t) = (wtT Q t).1 i := by
  rw [wtT_fst]
  suffices D.trace i ∘L PSquare.map D.j = PSquare.lift (innerSL ℝ) ∘L Tens.proj i from
    DFunLike.congr_fun this t
  refine PSquare.ext_sq (fun u => ?_)
  rw [trace, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, PSquare.map_sq, PSquare.map_sq, Tens.proj,
    PSquare.map_sq, PSquare.lift_sq, PSquare.lift_sq, Legs.proj_apply]
  change ⟪D.slice i (D.j u), D.slice i (D.j u)⟫ = ⟪u i, u i⟫
  simp only [real_inner_self_eq_norm_sq, h.slice_definite i (h.definite a u)]

end Valid
end Disk
end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
