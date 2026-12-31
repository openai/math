module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Trailer
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Chain
import OAI.NumberTheory.Langlands.PairTransport
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spark
import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase
import OAI.NumberTheory.Langlands.Price.Comparison

/-!
# Power quotes

Variant of Tuning: variable charges; asks upstream for sparks with incomplete prices. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

open _root_.CategoryTheory
variable {g : Focus O} {e : Spool f U}
variable {k : Mount e g} {r : Lens g} {a : O.Scope} {u : a.Open}


open Calibration Filter
open scoped Topology

class TipLaw : Prop where
  kindle {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    (join : Law.JoinPrinciple N)
    {C : DGCat.{0}} [Stable C] (p : Performance C N) {P : Price C.triCat}
    (reg : Regular p.action) (lit : Calibration.Lit p.action P)
    (factor : ∀ x, P.Factor P (fun y => p.action y x) (len N x))
    {ψ} (adm : ψ ∈ Calibration.dir p.action P) (small : Bound P ψ (1/100)) :
    Spark p.action P (fun X => (P.Z X).re + ψ X)

namespace Trailer

variable {P : Price O.C} {d : O.Acc}
variable [U.CI] [BUP.Law]

omit [Db.Law] in
lemma real_beckons (disp : ProjectsForward d P) :
    ∃ χ, Beckons d (fun _ X => (P.Z X).re) χ := by
  let Q := O.future.nowPrice (fun _ => P)
  refine ⟨fun Y => (Q.Z (d.obj Y)).re,fun Y X i => ?_⟩
  dsimp only
  rw [Price.Z_iso _ i.some]
  exact (Complex.continuous_re.tendsto _).comp (disp.fits.tendsto_Z X)

variable [Stock.StepLaw] [Law.Calc] [Law.PortCriterion] [PowerAPI] [TipLaw]

lemma forecast (v : Trailer d k r u) (h : f.Bright) (bank : f.T.Bank f.regionSeed)
    (l : Lively g) {z} (hz : z ∈ O.L.tube) (disp : ProjectsForward d (O.venue.P.price z))
    {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
    {band : (r.album a).Band p} {b : Budget}
    (fit : band.Fits b (O.venue.P.price z)) :
    Forecast d k (O.venue.P.price z) u r band b where
  spark := v.powered h bank disp fit
  quotes := by
    intro N _ _ _ _ _ j ψ χ L gj hc pos adm bound rise
    obtain ⟨real,w⟩ := real_beckons disp
    let P := O.venue.P.price z
    have r := l gj k.toCamera
    have lit := r.2 z hz
    let t := (100 * L)⁻¹
    have perturbed (i) : Spark (k.invite j) P (fun X => (P.Z X).re + t * ψ i X) := by
      refine TipLaw.kindle gj.join
        (k.showpiece.restrict (j.seq (U.rankedDiagT f.H)))
        r.1 lit (k.scale gj hz)
        ((dir (k.invite j) P).smul_mem t (adm i)) ?_
      intro X
      change |t * ψ i X| ≤ _
      have ts : 0 < t := by unfold t; positivity
      rw [abs_mul,abs_of_pos ts]
      refine (mul_le_mul_of_nonneg_left (bound i X) ts.le).trans (le_of_eq ?_)
      unfold t
      field_simp

    have plain := spark_close lit ((Price.Close.refl P).mono (by norm_num))
    have map {ξ} (s : Spark (k.invite j) P ξ) :
        Spark (k.showpiece.action.restrict (U.rankedDiagT f.H)) P ξ :=
      Spark.hc (by rw [restrict_restrict]; exact s) hc
    refine ⟨by positivity,fun Y => real Y + t * χ Y,real,
      v.powered h bank disp fit (fun i => map (perturbed i)) (fun Y X i =>
        (w Y X i).add (tendsto_const_nhds.mul (rise Y X i))),
      v.powered h bank disp fit (fun _ => map plain) w,fun Y => ?_⟩
    rw [add_sub_cancel_left]
    unfold t
    field_simp

def Produced (g : Focus O) (d : O.Acc) : Prop :=
  ∀ {e : Spool f U} (k : Mount e g) (r : Lens g) {a : O.Scope} (u : a.Open),
    Nonempty (Trailer d k r u)

lemma tomorrow (s : Produced g d) (h : f.Bright) (bank : f.T.Bank f.regionSeed)
    (l : Lively g) (disp : ∀ z ∈ O.L.tube, ProjectsForward d (O.venue.P.price z)) :
    Tomorrow g d :=
  fun k _ u r z hz => (s k r u).some.forecast h bank l hz (disp z hz)

end Trailer

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
