module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Marks traced through bounded ultraproducts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory DG _root_.Filter Lab


variable {I : Type} {U : UFrame I}

namespace Mark

section
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)

/-- A mark on a bounded ultraproduct is traced by component marks if
on each object, its section is realized by the component sections. -/
def Trace (n : ∀ i, Mark (C i)) (m : Mark K.cat) : Prop :=
  ∀ x : K.pre.Obj, ∃ y : K.pre.Obj, ∃ f : x ⟶ y,
    (∃ t : K.ob y ≅ m.obj (K.ob x),
      K.q.h.map f ≫ t.hom = m.arrow (K.ob x)) ∧
    (∀ᶠ i in U.f, ∃ t : y.1 i ≅ (n i).obj (x.1 i),
      (K.eval i).h.map f ≫ t.hom = (n i).arrow (x.1 i))
end

variable {ι : Type} {L : Lab ι}

/-- Compatibility with a fixed vector of translation across a catalog. -/
def Runs (B : Catalog U L) (n : ∀ i, Mark (B.C i)) (v : ι → ℝ) : Prop :=
  ∀ᶠ i in U.f, (n i).Translates (B.A i).P ((B.path i).vec v)

variable {B : Catalog U L} {P : Press B.C} {d : ℕ} {v : ι → ℝ} {n : ∀ i, Mark (B.C i)}

namespace Runs

variable (r : Runs B n v)
include r

theorem fare (s : B.Stock d) {z} (hz : z ∈ L.ctube) :
    ∀ᶠ i in U.f, ∀ x, B.bid z i ((n i).obj x) = B.bid (z - rc v) i x := by
  filter_upwards [r,s.lot] with i m l x
  unfold Catalog.bid
  rw [(m _ (l.safe.maps_closed hz)).fare, one_smul, sub_eq_add_neg z,
    Route.move, map_neg, Route.real, sub_eq_add_neg]

theorem send (s : B.Stock d) {z} (hz : z ∈ L.ctube) :
    B.Send B (fun i => i) (fun i => DMap.mk (n i).T) (z - rc v) z 1 := by
  apply Catalog.Send.of_bid (r := fun i => i) tendsto_id one_pos tendsto_const_nhds
  filter_upwards [r.fare s hz] with i f x
  rw [one_smul,B.bid_iso z (DMap.objMk (n i).T x)]
  exact f x

theorem band [Price.InitialAPI] (s : B.Stock d) :
    B.SendBand B (fun i => i) (fun i => DMap.mk (n i).T) := by
  apply Catalog.SendBand.of_sends (c := 4*d + 4*d) tendsto_id
  filter_upwards [r,s.lot] with i m l
  have w := (B.M i).base_mem
  exact ((Chart.Quotes.mk_iff (n i).T).mpr (m _ ((B.M i).tube_subset_ctube w))).coarse
    l.bench l.bench ((B.M i).tube_subset_ctube (by simpa [mem_tube])) w w w

theorem admits [BookLaw] [Price.InitialAPI] (s : B.InPrint d P) :
    (B.K P).Admits (B.K P) (fun i => i) (fun i => DMap.mk (n i).T) :=
  (r.send s.stock (L.tube_subset_ctube L.base_mem)).admits s s
    (by simpa [mem_ctube] using L.tube_subset_ctube L.base_mem) L.base_mem (r.band s.stock)

end Runs

theorem Trace.translates [BookLaw] (s : B.InPrint d P) {m}
    (t : Trace (B.K P) n m) (r : Runs B n v) :
    m.Translates (B.print P).P v := by
  intro z hz
  refine ⟨one_pos, fun X => ?_⟩
  obtain ⟨x,⟨i⟩⟩ := s.valid.exists_rep X
  obtain ⟨y,_,⟨j,_⟩,h⟩ := t x
  rw [one_smul, ← (B.print P).P.fare_iso _ i, ← (B.print P).P.fare_iso _ (j ≪≫ m.h.mapIso i)]
  have hw : z - rc v ∈ L.ctube := by simpa [mem_ctube]
  refine tendsto_nhds_unique (s.fare hz y) ((s.fare hw x).congr' ?_)
  filter_upwards [r.fare s.stock hz,h] with i f ⟨e,_⟩
  exact ((B.bid_iso z e).trans (f _)).symm

end Mark
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
