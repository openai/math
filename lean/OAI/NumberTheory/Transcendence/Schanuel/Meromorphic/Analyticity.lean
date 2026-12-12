module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Averages
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Jets

/-! # Analytic laws of sheetTransport, and analytic variation of exactTransport -/

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
variable [Fintype Z] [DecidableEq Z]

lemma analytic_exactTransport (p q : Point A Z) (D : ℕ) {z : ℂ}
    (hz : segment ℝ q.z z ⊆ Base L) :
    AnalyticAt ℂ (fun t => exactTransport p (q.move t) D) z := by
  refine Leakage.analyticAt_l2.mpr fun a b => ?_
  simpa using (jet_exactTransport p q D a b analyticAt_const analyticAt_id (seg_self p) hz).1

lemma analytic_sheetTransport (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
    {z : ℂ} (hz : segment ℝ w.z z ⊆ Base L) :
    AnalyticAt ℂ (fun t => sheetTransport p q D (w.move t)) z :=
  Leakage.analyticAt_l2.mpr (analytic_air_entry p q D w hz)

lemma analytic_arc (P Q : Vertex A Z) (D : ℕ) {s : ℂ}
    (hP : segment ℝ P.z (P.path s) ⊆ Base L)
    (hQ : segment ℝ Q.z (Q.path s) ⊆ Base L) :
    AnalyticAt ℂ (fun t => exactTransport (P.atZ t) (Q.atZ t) D) s :=
  Leakage.analyticAt_l2.mpr fun a b =>
    (jet_exactTransport _ _ D a b (P.path_analytic s) (Q.path_analytic s) hP hQ).1

lemma laws (hA : 0 < A.deg) : TransportLaws A Z where
  sheetTransport_shift := sheetTransport_shift
  sheetTransport_band p q D w j := wave_band p w q D j 0
  analytic_sheetTransport := analytic_sheetTransport
  principal p q D a b n hn := by
    let f := fun t => sheetTransport p q D (p.move t) a b -
      if a = b.2 then (t-q)^b.1.val else 0
    rw [taylorSeries_comp_const_add 0 p.z f, add_zero]
    exact principal hA p q D a b n hn
  jet p q D a b := by
    rw [taylorSeries_comp_const_add 0 q.z (fun t => sheetTransport p q.z D (q.move t) a.2 b), add_zero]
    exact coeff_exactTransport p q D a b
  analytic_exactTransport := analytic_exactTransport
  exactTransport_band p q D i j := wave_band p q q.z D j i
  trip_band := trip_band

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
