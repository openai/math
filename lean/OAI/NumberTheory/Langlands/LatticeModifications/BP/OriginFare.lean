module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Origin
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Price representation at the origin

Compare the price with *any*
representative of *any* shared object, in particular any value in the
shared category reached by ticket or by delay.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open Lab XP _root_.CategoryTheory DG _root_.Filter Topology

variable {ι σ : Type} [Finite σ] {L : Lab σ} {M : Lab (Option σ)} {A : Scene L}
variable (m : Seal.Mode) (X : Gadget A M)

local notation "R" => railPath σ
local notation "W" => X.V.defer L R
local notation "K" => Catalog.bup (X.V.deferCat L R)

/-- Prices in the shared world are available at *every* tube coordinate, recovering
the ordinary prices and matching boundary fares from the paid side. -/
structure PricedOrigin (z : σ → ℂ) : Prop where
  staffed : (W).Staffed
  complete : ((W).P.price z).Complete

  shared (Y) : (W).P.fare z Y = ((W).P.price z).fare Y
  ordinary {F} : A.Ticket m X.V R X.g 1 F → ∀ Z,
    ((W).P.price z).fare (F.obj Z) = ((A.sec m).P.price z).fare Z
  paid (Y) :
    ((W).P.price z).fare ((X.V.delay L R).obj Y) = X.V.P.fare (duo z 0) Y

  representative {Y : (W).C.Obj} {y : (K).pre.Obj} : Nonempty ((K).ob y ≅ Y) →
    Tendsto (fun i => X.V.P.fare (duo z 0) (y.val i)) UFrame.omega.f
      (𝓝 (((W).P.price z).fare Y))

  door : R z = duo z 0
  closed : duo z 0 ∈ M.ctube
  approaches : (𝓝[M.tube] (duo z 0)).NeBot
  paidLimit (Y) :
    Tendsto (fun w => (X.V.P.price w).fare Y) (𝓝[M.tube] (duo z 0)) (𝓝 (X.V.P.fare (duo z 0) Y))

  valid : (K).Valid
  bid (i Y) : (X.V.deferCat L R).bid z i Y = X.V.P.fare (duo z 0) Y
  paidBase : M.base ∈ M.tube

variable {m X} {p : Regalia ι} {u : ι → σ → ℝ} {v : ℝ} {wage}

private lemma width_door (z : σ → ℂ) : R z = duo z 0 := by
  have e : R 0 = 0 := by simp [railPath]
  have a : re (R z) = re (duo z 0) := by rw [(R).re_run, e, royal_vec]; simp
  have b : im (R z) = im (duo z 0) := by rw [(R).im_run, e, royal_vec]; simp
  exact funext fun i => Complex.ext (congrFun a i) (congrFun b i)

theorem Origin.prices [BookLaw] (h : Origin m X p u v wage) {z} (hz : z ∈ L.tube) :
    PricedOrigin m X z := by
  have l := h.valid.license
  have d := l.stock.inPrint
  have inside := L.tube_subset_ctube hz
  have closed : duo z 0 ∈ M.ctube := width_door z ▸ l.safe.maps_closed inside
  refine ⟨l.staffed, d.complete hz, d.bench.fare_eq hz, fun t Z => ?_,fun Y => ?_,
    fun {Y y} i => ?_,width_door z,closed,neBot_tube closed,l.bench.tendsto_fare closed,
    d.valid,fun i Y => ?_,M.base_mem⟩
  · rw [← d.bench.fare_eq hz, ← h.valid.staffed.bench.fare_eq hz]
    exact ((Venue.Leg.of_shows h.valid.staffed l.staffed t.shows inside).fare Z).trans
      (one_smul ℝ _)
  · rw [← d.bench.fare_eq hz, ← width_door]
    exact ((h.priced inside).fare Y).trans (one_smul ℝ _)
  · rw [← d.bench.fare_eq hz, ← (W).P.fare_iso z i.some, ← width_door]
    exact (d.fare inside y).congr (fun i => one_smul ℝ _)
  · rw [← width_door]
    exact one_smul ℝ _

theorem Origin.payLimit (h : Origin m X p u v wage)
    {Y : (W).C.Obj} {y : (K).pre.Obj} (i : Nonempty ((K).ob y ≅ Y)) :
    Tendsto (fun n => off X p u (y.val n)) UFrame.omega.f (𝓝 (shared X p u Y)) := by
  rw [← h.extension.isCharge.iso i.some]
  exact h.limits y

end OAI.NumberTheory.Langlands.LatticeModifications.BP
