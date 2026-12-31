module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Loop
public import OAI.NumberTheory.Langlands.LatticeModifications.Sale
public import OAI.NumberTheory.Langlands.BUP.Issue
import OAI.NumberTheory.Langlands.BUP.Summable.BUPArrow
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# Palm square: roll a bare assignment

The assembled bare assignment issues via the width deferrals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open CategoryTheory DG Lab _root_.Filter Topology
open Catalog (family)

variable {I ι κ : Type} {U : UFrame I}
  {L : Lab ι} {M : Lab κ} {p : Route ι κ} {B : Catalog U M} {d : ℕ}


variable {A : Scene L} {m : Seal.Mode} {k : ℝ}

structure Contract (m : Seal.Mode) (p : Route ι κ) (B : Catalog U M)
    (g : ∀ i, A.seed.Rep (B.C i).Obj)
    (y : ∀ i, (B.C i).Obj → ℂ) (wage : (A.sec m).C.Obj → ℂ) : Prop where
  sold (i) : A.SoldAt m (B.A i) (rail p B i) (g i) 1
  tender (i) : A.Tender m (B.A i) (rail p B i) (g i) (y i) wage

variable [BookLaw] [Price.InitialAPI] (h : Loop L p B d) (a : (A.sec m).Staffed)
include h a

private theorem promenade {f : ∀ i, (A.sec m).C ⟶ (delayed L p B i).C}
    (t : ∀ i, (A.sec m).Leg (delayed L p B i) L (.id _) (.id _) (f i) 1) :
    ∃ F, (dc L p B).bup.Exec f F ∧
      (A.sec m).Leg (dc L p B).book L (.id _) (.id _) F 1 := by
  have r {z} (hz : z ∈ L.ctube) : (dc L p B).Roll (A.sec m) f z z 1 :=
    .of_quotes (t := fun _ => 1) one_pos
      (by change Tendsto (fun _ => 1 * 1) _ _; rw [mul_one]; exact tendsto_const_nhds)
      (Eventually.of_forall fun i => t i hz)
  have b := L.tube_subset_ctube L.base_mem
  have e := (r b).exec h.dstock.inPrint L.base_mem (.of_sends
    (Eventually.of_forall fun i => (t i).base.coarse a.bench (h.bench i)
      b L.base_mem L.base_mem L.base_mem))
  exact ⟨_, e, fun _ hz => (r hz).quotes h.dstock.inPrint hz e⟩

variable [SealLaw]

theorem Contract.promenade (r : A.Ready)
    {g : ∀ i, A.seed.Rep (B.C i).Obj} {y : ∀ i, (B.C i).Obj → ℂ}
    {wage : (A.sec m).C.Obj → ℂ}
    (c : Contract m p B g y wage) (s : Salary L p B k y)
    {X} (q : B.bup.Issues g X) :
    ∃ F, A.At m (dc L p B).book.P.price (X.post (halve L p B).h) 1 F ∧
      F.collect 1 ((dc L p B).bup.take (later L p B y)) = wage := by
  choose f t using c.sold
  obtain ⟨F,e,l⟩ := Palm.promenade h a (f := f) fun i =>
    Venue.Leg.of_shows a (h.license i).staffed (t i).shows
  have k := h.dstock.inPrint
  refine ⟨F, ⟨?_, l.shows a h.dstaffed⟩, ?_⟩
  · exact (e.issues _).glimmers (h.via.issues q) k.valid k.thin
      (.of_iso fun i => (t i).gen)
  · rw [DMap.collect_one]
    funext x
    apply tendsto_nhds_unique (((s.purse h).cash.summable k).exec k.valid e x)
    refine tendsto_const_nhds.congr fun i => ?_
    have v := (c.tender i).via r (h.license i) (s.through i) (t i)
    rw [DMap.collect_one] at v
    exact congrFun v.symm x

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
