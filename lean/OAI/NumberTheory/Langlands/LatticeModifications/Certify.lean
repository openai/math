module

public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Density
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-! # Certification of section prices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {ι : Type}

namespace Lab.Chart.Bench
open _root_.Filter Topology

theorem linked {L : Lab ι} {C : TriCat.{0}} {P : L.Chart C} {b}
    (a : P.Bench b) {z w} (hz : z ∈ L.tube) (hw : w ∈ L.tube) :
    ∃ d, (P.price z).Close (P.price w) d := by
  refine L.convex_tube.isPreconnected.induction₂'
    (fun x y => ∃ d, (P.price x).Close (P.price y) d) ?_ ?_ hz hw
  · intro z hz
    apply ((a.cont z hz).eventually ((P.price z).eventually_close zero_lt_one)).mono
    exact fun _ h => ⟨⟨_,h⟩,_,h.symm⟩
  · rintro _ _ _ _ _ _ ⟨_,h⟩ ⟨_,g⟩
    exact ⟨_,h.trans g⟩

end Lab.Chart.Bench

namespace Studio.Valid

variable {U : Studio ι} {L : Lab ι} {b : ℕ}
  [CanvasLaw] (v : U.Valid L b) (m : Seal.Mode)
include v

theorem bench : ((U.stage L).sec m).P.Bench b := by
  have y := U.heart.master.toGood
  have d := fun z h => DG.DMap.shows_one.mp ((v.look m y).shows (z := z) h)
  have w := (v.priced y).bench.over v.inside
  have : Finite ι := v.rich.finite
  apply w.pull (fun h => d _ h)
  intro X
  apply L.ext_on_tube
  intro z hz
  rw [← w.charge hz]
  refine Eq.trans ?_ ((d _ hz).charge X).symm
  exact ((v.works.models.charge hz _).symm.trans ((v.ready.display m hz).charge X))

theorem joined : (U.stage L).Joined m := fun _ _ => (v.bench m).linked

open Lab

theorem passport {Y} {r} (y : Mint.Good (H := U.heart) Y r) :
    ((U.stage L).sec m).Passport
      (U.test.venue Y.metal.price (v.priced y).feasible) (.id ι) r (U.look Y L m) := by
  have : Finite ι := v.rich.finite
  have e : (Route.id ι).Enters L U.test.cone := .of_maps (fun _ h => v.inside h)
  exact .extend (v.bench m) (v.priced y).bench e.toSafe
    (fun _ h => ((v.look m y).shows h).quotes (v.bench m) (v.priced y).bench h (v.inside h))

end Studio.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
