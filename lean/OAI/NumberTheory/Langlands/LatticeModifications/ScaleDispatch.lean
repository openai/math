module

import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.MassBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.FinePrint
public import OAI.NumberTheory.Langlands.LatticeModifications.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Valid.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget

/-!
# Polynomial meaning of issued prices

A bare ticket into a paid till defers it along earlier widths.
We express the representation theorem on polynomials by giving
all the derivatives in those directions, directly on limits and
fully identified with script issuance.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory _root_.Filter Topology Lab

namespace VenueHelp
variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {V : Venue M} {p : Route ι κ}

/-- Representatives of deferred objects. -/
def Ships (V : Venue M) (L : Lab ι) (p : Route ι κ)
    (X : ℕ → V.C.Obj) (Y : (V.defer L p).C.Obj) :=
  ∃ x : (V.deferCat L p).bup.pre.Obj,
    x.1 = X ∧ Nonempty ((V.deferCat L p).bup.ob x ≅ Y)

variable [BookLaw] (v : V.License L p)
include v


theorem ships (Y) : ∃ X, Ships V L p X Y :=
  let ⟨x,e⟩ := v.stock.inPrint.valid.exists_rep Y
  ⟨_,x,rfl,e⟩

variable {X Y} (r : Ships V L p X Y)
include r

theorem fare {z} (hz : z ∈ L.ctube) :
    Tendsto (fun n => V.P.fare (p z) (X n)) UFrame.omega.f
      (𝓝 ((V.defer L p).P.fare z Y)) := by
  obtain ⟨x,rfl,⟨e⟩⟩ := r
  rw [← Chart.fare_iso _ _ e]
  exact (v.stock.inPrint.fare hz x).congr' (Eventually.of_forall fun i => one_smul ℝ _)

theorem money {q} (h : V.Through (p L.base) q) :
    Tendsto (fun n => q (X n)) UFrame.omega.f (𝓝 (V.late L p q Y)) := by
  obtain ⟨x,rfl,⟨e⟩⟩ := r
  rw [← (v.late h).isCharge.iso e]
  exact (h.defer.summable v.stock.inPrint).tendsto v.stock.inPrint.valid x

end VenueHelp


namespace Scene.Passbook.Valid

variable {σ : Type} {L : Lab σ} {A : Scene L} {d : Direction L}
    {P : A.Passbook d} {m : Seal.Mode} {dim : ℕ}
    [BookLaw] (h : P.Valid m dim)
    {F} (f : A.Ticket m P.till.home d.old P.seed 1 F)
    {X : ℕ → P.till.home.C.Obj} {Y}
    (r : VenueHelp.Ships _ _ _ X (F.h.obj Y))

include h f r

theorem fare_limit (b : (A.sec m).Staffed)
    {z} (hz : z ∈ L.ctube) :
    Tendsto (fun i => P.till.home.P.fare (d.old z) (X i)) UFrame.omega.f
      (𝓝 ((A.sec m).P.fare z Y)) := by
  have k := ((Venue.Leg.of_shows b h.license.staffed f.shows) hz).fare Y
  rw [one_smul] at k
  change _ = (A.sec m).P.fare z Y at k
  rw [← k]
  exact VenueHelp.fare h.license r hz

variable [SealLaw] (a : A.Ready)
include a

theorem issue_limit {s} (e : d.Eligible s) :
    Tendsto (fun i => P.till.register.pay s (X i)) UFrame.omega.f
      (𝓝 (P.issue m s Y)) := by
  have b := h.valid.register.through_old e
  rw [← (h.tender s).via a h.license b f, DG.DMap.collect_apply, inv_one, one_smul]
  exact VenueHelp.money h.license r b


theorem scaleGloss_limit {s} (e : d.Eligible s) (l) :
    Tendsto (fun i => runeAt 0 (l.map d.old.vec) (P.till.register.read s (X i))) UFrame.omega.f
      (𝓝 (P.issue m (d.scaleGloss l s) Y)) := by
  refine (issue_limit h f r a (e.scaleGloss h.valid.direction l)).congr'
    (Eventually.of_forall fun i => ?_)
  simp only [Register.pay, h.valid.register.scaleGloss e.sound, runeAt, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, MvPolynomial.aeval_eq_eval]

end Scene.Passbook.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
