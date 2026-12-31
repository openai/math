module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Purse
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.BUP.Via
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.QuotesUtil

/-!
# Palm square: restrict a book along a width route

There is a leg from the VP book to the book of deferrals to width prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open CategoryTheory DG Lab _root_.Filter Topology
open Catalog (family)

variable {I ι κ : Type} {U : UFrame I}
  {L : Lab ι} {M : Lab κ} {p : Route ι κ} {B : Catalog U M} {d : ℕ}


structure Loop (L : Lab ι) (p : Route ι κ) (B : Catalog U M) (d : ℕ) : Prop where
  ci : U.CI
  finite : Finite ι
  finiteM : Finite κ
  lot (i) : B.Lot d i
  scale (i) : B.scale i = 1
  safe : p.Safe L M

variable (L p B)

abbrev rail (p : Route ι κ) (B : Catalog U M) (i : I) := (B.path i).comp p

/-- Deferred at width. -/
abbrev delayed (i : I) := (B.A i).defer L (rail p B i)

abbrev delay (i : I) := (B.A i).delay L (rail p B i)

abbrev dc := family U (delayed L p B)

abbrev halve := B.bup.send (dc L p B).bup id (delay L p B)

structure Salary (k : ℝ) (y : ∀ i, (B.C i).Obj → ℂ) : Prop where
  charge (i) : IsCharge (C := (B.C i).triCat) (y i)
  funds (i) : (B.A i).Funds (rail p B i L.base) k (y i)


def later (y : ∀ i, (B.C i).Obj → ℂ) (i : I) : (delayed L p B i).C.Obj → ℂ :=
  (B.A i).late L (rail p B i) (y i)

variable {L p B}

namespace Loop

variable (h : Loop L p B d)
include h

theorem stock : B.Stock d := ⟨h.ci, h.finiteM, Eventually.of_forall h.lot⟩

theorem base : p L.base ∈ M.ctube :=
  h.safe.maps_closed (L.tube_subset_ctube L.base_mem)

theorem license (i) : (B.A i).License L (rail p B i) :=
  ⟨⟨(h.lot i).finite, _, (h.lot i).bench⟩, h.finite, (h.lot i).safe.comp h.safe⟩

variable [BookLaw]

theorem licenseB : B.book.License L p :=
  ⟨⟨h.finiteM, _, h.stock.inPrint.bench⟩, h.finite, h.safe⟩

theorem bench (i) : (delayed L p B i).P.Bench d :=
  have := h.finite
  have := (h.lot i).finite
  (Venue.stock_deferCat (h.lot i).bench (h.license i).safe).inPrint.bench

theorem dstock : (dc L p B).Stock d :=
  ⟨h.ci, h.finite, Eventually.of_forall fun i =>
   ⟨h.finite, h.bench i, (Route.enters_id L).toSafe, one_pos⟩⟩

theorem dstaffed : (dc L p B).book.Staffed :=
  ⟨h.finite, _, h.dstock.inPrint.bench⟩


private theorem send {z} (hz : z ∈ L.ctube) :
    B.Send (dc L p B) id (delay L p B) (p z) z 1 :=
  .of_quotes (t := fun _ => 1) tendsto_id one_pos tendsto_const_nhds
    (Eventually.of_forall fun i => congrArg _ (h.scale i).symm)
    (Eventually.of_forall fun i => (h.license i).leg hz)

variable [Price.InitialAPI]

theorem via :
    B.bup.Via (dc L p B).bup id (delay L p B) (halve L p B) := by
  apply (h.send (L.tube_subset_ctube L.base_mem)).via h.stock.inPrint h.dstock.inPrint
    h.base L.base_mem
  apply Catalog.SendBand.of_sends (c := 4*d + 4*d) tendsto_id
  exact Eventually.of_forall fun i =>
    (h.license i).leg.base.coarse (h.lot i).bench (h.bench i)
      ((h.lot i).safe.maps_closed h.base) L.base_mem (B.M i).base_mem L.base_mem

theorem leg : B.book.Leg (dc L p B).book L p (.id ι) (halve L p B) 1 :=
  fun _ hz => (h.send hz).quotes h.stock.inPrint h.dstock.inPrint
    (h.safe.maps_closed hz) hz h.via

end Loop

namespace Salary
variable {k : ℝ} {y : ∀ i, (B.C i).Obj → ℂ}
  (s : Salary L p B k y) (h : Loop L p B d)
include s

theorem through (i) : (B.A i).Through (rail p B i L.base) (y i) :=
  (s.funds i).through (s.charge i)

include h

theorem paid : B.Paid (p L.base) k y :=
  Eventually.of_forall fun i x => by
    rw [Catalog.bid, h.scale, one_smul]
    exact s.funds i x

theorem purse [BookLaw] : Venue.Purse U (delayed L p B) L.base (later L p B y) :=
  ⟨Eventually.of_forall fun i => ((h.license i).late (s.through i)).isCharge,
    k, Eventually.of_forall fun i =>
      (s.through i).late_funds (h.license i).stock (L.tube_subset_ctube L.base_mem) (s.funds i)⟩

variable [Price.InitialAPI]

theorem cash : B.Cash y := by
  obtain ⟨t, ht, r⟩ := (mem_tube.mp M.base_mem).exists_fitsC (p L.base - M.base)
  refine ⟨Eventually.of_forall s.charge, max k 0 * Real.exp (6*d*(1+t)),
    Eventually.of_forall fun i x => ?_⟩
  rw [Catalog.bid, h.scale, one_smul]
  have g := (h.lot i).bench
  have w := (h.lot i).safe
  have b := w.maps_closed h.base
  apply (s.funds i |>.mono g b (le_max_left k 0)).cost g
    (w.maps_closed (M.tube_subset_ctube M.base_mem)) b ht.le _ (le_max_right _ _)
  change (B.M i).FitsC (B.path i (p L.base) - _) _
  rw [← (B.path i).lin_sub]
  exact w.fitsC_im r ht.le


variable [BookLaw]

theorem take_funds : B.book.Funds (p L.base) k (B.bup.take y) :=
  (s.cash h).take_funds h.stock.inPrint h.base (s.paid h)

theorem take_through : B.book.Through (p L.base) (B.bup.take y) :=
  (s.take_funds h).through ((s.cash h).take_isCharge h.stock.inPrint)

theorem collect : (halve L p B).collect 1 ((dc L p B).bup.take (later L p B y)) =
    B.bup.take y :=
  h.via.collect h.stock.inPrint.valid h.dstock.inPrint.valid
    ((s.cash h).summable h.stock.inPrint)
    ((s.purse h).cash.summable h.dstock.inPrint)
    tendsto_id one_ne_zero tendsto_const_nhds
    (Eventually.of_forall fun i =>
      ((delay L p B i).collect_eq_iff _ _ one_ne_zero).mp ((h.license i).collect (s.through i)))

end Salary

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
