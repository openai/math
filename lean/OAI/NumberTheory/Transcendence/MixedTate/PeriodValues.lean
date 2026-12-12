module

public import OAI.NumberTheory.Transcendence.MixedTate.Period
public import OAI.NumberTheory.Transcendence.MixedTate.MT.API
public import OAI.NumberTheory.Transcendence.MixedTate.MZVPaths
public import OAI.NumberTheory.Transcendence.Curves.Integrals.TraversePeriods
import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.Proof
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-!
# MZVs, polylogs and Dirichlet values as periods
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Curves Groups

private lemma lip_mem {ξ : ℂˣ} (hq : ξ.val ∈ qbar) (i) : liPole ξ i ∈ qbar := by
  cases i
  · exact qbar.zero_mem
  · exact qbar.inv_mem hq

lemma MTPaths.liMatrix (hp : MTPaths) {ξ : ℂˣ} (hq : ξ.val ∈ qbar) (n) :
    IsMixedTate (liMatrix ξ n).toSys :=
  hp (lip_mem hq) ⟨qbar.zero_mem,qbar.one_mem⟩ ⟨qbar.one_mem,qbar.neg_mem qbar.one_mem⟩ n

theorem PeriodMZV.assemblyStep [FreeLine] (hp : MTPaths) (hr : Hoffman.Realization) :
    PeriodMZV :=
  Paths.mzv_mem hr RT (fun n i j => RSys.Pred.mem_periodRing
    (hp.liMatrix (ξ := 1) qbar.one_mem n) i j)

section

variable [FreeLine]

lemma pathLi_step {ξ : ℂˣ} (ho : IsOfFinOrder ξ) (d) {p : RSys.Pred qbar HT}
    (t : p.TensorClosed) (h : p (liMatrix ξ (d+1)).toSys) :
    p (TMatrix.step d (pathLi d ξ)).toSys :=
  t.epi h (liProjection_dhom ho d).isHom (TMatrix.msurj_toBet.mpr (liProjection_msurj d))

lemma MTPaths.pathLi_step_mixedTate (hp : MTPaths) {ξ : ℂˣ}
    (hq : ξ.val ∈ qbar) (ho : IsOfFinOrder ξ) (d) :
    IsMixedTate (TMatrix.step d (pathLi d ξ)).toSys :=
  pathLi_step ho d tensorClosed_isMixedTate (hp.liMatrix hq _)

lemma pathLi_mem_RT (hp : MTPaths) {ξ : ℂˣ}
    (hq : ξ.val ∈ qbar) (ho : IsOfFinOrder ξ) (d) : pathLi d ξ ∈ RT :=
  RSys.Pred.mem_periodRing (hp.pathLi_step_mixedTate hq ho d) 0 1

theorem PeriodDirichlet.assemblyStep (hp : MTPaths) :
    PeriodDirichlet :=
  fun i => i.val_mem RT (fun _ hq ho => pathLi_mem_RT hp hq ho _)

theorem DirichletCurve.assemblyStep [CurveTopo] [IteratedComparison] :
    DirichletCurve := by
  intro i
  refine i.val_mem Curves.periodField.toSubalgebra (fun ξ hq ho => ?_)
  have ht (n) : matrixField qbar (liMatrix ξ n).P ≤ Curves.periodField :=
    matrixField_le_iff.mpr (pathMatrix_period _ _ _ (lip_mem hq)
      qbar.zero_mem qbar.one_mem qbar.one_mem (qbar.neg_mem qbar.one_mem) n)
  have hh := pathLi_step ho (i.n-1) (RSys.tensorClosed_matrixField_le _) (ht _)
  exact matrixField_le_iff.mp hh 0 1

end

end OAI.NumberTheory.Transcendence.MixedTate
