module

public import OAI.NumberTheory.Langlands.LatticeModifications.RegisterMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Purse
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
import OAI.NumberTheory.Langlands.LatticeModifications.PaymentBudget
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Limit payments at a family of tills
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open Lab Collapse _root_.Filter Topology
open Catalog (family)

variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type}
    (U : UFrame I) (T : I → Till d)

abbrev grounds : I → Venue d.cone := fun i => (T i).home

abbrev merger := Venue.mix U (grounds T)

abbrev hall := family U (grounds T)

abbrev wages (s : d.desk.Script) := fun i => (T i).register.pay s

abbrev payroll (s : d.desk.Script) := Venue.pool U (grounds T) (wages T s)

/-- Traced mark through the merger. -/
def Lift (e : d.desk.E) (m : Mark (merger U T).C) :=
  Mark.Trace (hall U T).bup (fun i => (T i).mark e) m

structure League (dim : ℕ) : Prop where
  finite : Finite σ
  ci : U.CI
  valid : ∀ᶠ i in U.f, (T i).Valid dim

namespace League

variable {U T} {dim : ℕ} (v : League U T dim) {s : d.desk.Script}
include v

theorem crew : Venue.Crew U (grounds T) :=
  ⟨v.ci,inferInstance,dim,v.valid.mono fun _ h => h.bench⟩

theorem direction : d.Valid :=
  let ⟨_, h⟩ := v.valid.exists
  h.direction

theorem ready : d.old L.base ∈ d.cone.ctube :=
  v.direction.safe.maps_closed (L.tube_subset_ctube L.base_mem)

theorem purse (h : d.Eligible s) : Venue.Purse U (grounds T) (d.old L.base) (wages T s) where
  eventually := v.valid.mono fun _ p => p.register.charge_pay h.sound
  bound := by
    obtain ⟨t,r,g⟩ := h.reach v.direction L.unit_pos
    rw [Lab.base,Route.ic_of_zero v.direction.zero]
    exact ⟨_,v.valid.mono fun _ p => p.register.funds g⟩

theorem runs (e) : Mark.Runs (hall U T) (fun i => (T i).mark e) (d.desk.v e) :=
  v.valid.mono fun _ p => p.moves e

variable [BookLaw]

theorem license : (merger U T).License L d.old :=
  ⟨v.crew.mix,v.finite,v.direction.safe⟩

theorem moves {e m} (p : Lift U T e m) :
    m.Translates (merger U T).P (d.desk.v e) :=
  Mark.Trace.translates v.crew.stock.inPrint p (v.runs e)

variable [Price.InitialAPI]

theorem through (h : d.Eligible s) :
    (merger U T).Through (d.old L.base) (payroll U T s) :=
  (v.purse h).pool v.crew v.ready

theorem tendsto (h : d.Eligible s) (x : (hall U T).bup.pre.Obj) :
    Tendsto (fun i => wages T s i (x.1 i)) U.f
      (𝓝 (payroll U T s ((hall U T).bup.ob x))) :=
  let p := v.crew.stock.inPrint
  (((v.purse h).base v.crew v.ready).cash.summable p).tendsto p.valid x

end League
end OAI.NumberTheory.Langlands.LatticeModifications.Till
