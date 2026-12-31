module

public import OAI.NumberTheory.Langlands.DG.Hull
public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceCurtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.DG.Graph.Coach
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.TrimCoach
import OAI.NumberTheory.Langlands.BUP.Issues.SeriesCoach
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.At.Cord
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# Drawing from Echoes on a clipped graph
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory _root_.Filter DG Lab Venue Catalog

/-- Curtain sample seam restricted to catalogue families. -/
def Condense (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop :=
  ∀ {I ι : Type} {U : UFrame I} {L : Lab ι} {V : I → Venue L}
    [Stable (family U V).bup.pre] {d} {x : ∀ i, (V i).C.Obj → ℂ}
    (s : ∀ i, Performance (V i).C N),
    (family U V).Stock d → Purse U V L.base x →
    (∀ i, (V i).Festive (s i)) → (∀ i, x i ∈ (V i).curtain (s i)) →
    ∃ t, (mix U V).Festive t ∧ pool U V x ∈ (mix U V).curtain t ∧
      Nonempty ((family U V).bup.SeriesMove (fun i => (s i).action) t.action)

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {I ι : Type} {U : UFrame I} {L : Lab ι}

namespace Lab.Venue

/-- Row carriage and fee compatible with the echo. -/
def RowRide {G H : Graph} (r : G.Carriage N) (d : G.Dap H)
    (V : Venue L) (Y : H.Rep V.C.Obj) (x : V.C.Obj → ℂ) : Prop :=
  ∃ s, V.Festive s ∧ x ∈ V.curtain s ∧
    ∃ b : H.Carriage N, b.Rides Y.trace s.action ∧
      Nonempty ((d.saloon N).Gloss ((d.fill Y).pre r.fold) (Y.pre b.fold))

end Lab.Venue

variable [BookLaw] [Price.InitialAPI] [SealLaw] [MoritaLaw] [CurtainLaw N]

namespace Scene.Dense

variable {A : Scene L} {m : Seal.Mode} {e : Performance (A.sec m).C N}
    {V : I → Venue L} {x : ∀ i, (V i).C.Obj → ℂ}
    {f : (A.sec m).C ⟶ (mix U V).C} {b : ℕ}
    {G : Graph} {H : I → Graph}
    {g : Graph.Map G A.seed} {Y : ∀ i, (H i).Rep (V i).C.Obj}
    {d : ∀ i, G.Dap (H i)} {r : G.Carriage N}

variable (k : A.Dense m g)
    (seam : Condense N)
    (a : A.Acoustic m) (st : (A.sec m).Staffed) (u : (A.sec m).Festive e)
    (rides : r.Rides ((A.gen m).pre g).trace e.action)
include k seam a st u rides

omit [Price.InitialAPI] in
private theorem trimmed (h : (family U V).Echoes (A.sec m) ((A.gen m).pre g)
      (fun i => (d i).fill (Y i)) f)
    (tot : Graph.Dap.Total U.f d)
    (s : (family U V).Stock b) (w : Purse U V L.base x)
    (row : ∀ i, (V i).RowRide r (d i) (Y i) (x i)) :
    bill U V f x ∈ (A.sec m).curtain e := by
  have i := s.inPrint
  have := i.valid.pre_stable
  choose p fest fee oth using row
  obtain ⟨t,j,c,⟨mvt⟩⟩ := seam p s w fest fee
  choose bc l n using oth
  have y := h.issues.rides mvt i.valid i.thin tot l n
  have v := a.ready.crop m g
  have ac := v.cord_acoustic (a.ready.pre g) (fun _ _ => a.narrow _ _)
  have sh : ∀ ⦃z⦄, z ∈ L.tube → f.Shows ((A.sec m).P.price z) ((mix U V).P.price z) 1 :=
    fun _ hz => (h.toPassport.open_quotes hz).shows st.bench i.bench hz hz
  have := k.iso
  have move := v.cord_slide ac (fun _ hz => m.complete (i.complete hz))
    (Access.shows sh) u j rides y
  exact CurtainLaw.draws st u move L.base_mem L.base_mem (sh L.base_mem) _ c

theorem mail (h : (family U V).Echoes (A.sec m) ((A.gen m).pre g)
      (fun i => (d i).fill (Y i)) f)
    (tot : Graph.Dap.Total U.f d)
    (s : (family U V).Stock b) (w : Purse U V L.base x)
    (row : ∀ᶠ i in U.f, (V i).RowRide r (d i) (Y i) (x i)) :
    bill U V f x ∈ (A.sec m).curtain e := by
  obtain ⟨R,j,s',w',_,h',eqn⟩ := h.trim s w row
  have tot' : Graph.Dap.Total U.f (fun i => d (R i)) :=
    ⟨fun x => R.tendsto.eventually (tot.ok x), fun e => R.tendsto.eventually (tot.has e)⟩
  rw [eqn]
  exact trimmed k seam a st u rides h' tot' s' w' j

end Scene.Dense
end OAI.NumberTheory.Langlands.LatticeModifications
