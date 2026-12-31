module

public import OAI.NumberTheory.Langlands.LatticeModifications.Throttle
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Compare
public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Engrave
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Glide

/-!
# Streak engraving
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG Lab _root_.Filter

variable [BookLaw] [Price.InitialAPI]

theorem publish {ι J : Type} {L : Lab ι} {U : UFrame J} (B : Catalog U L)
    {d : ℕ} (stock : B.Stock d) {S : ∀ i, Streak (B.C i)} {v : ι → ℝ}
    {F : ∀ i, B.C i ⟶ (shape ⤇ B.C i)}
    (f : ∀ i, Reel (S i).toRay (F i))
    (s : ∀ᶠ i in U.f, Runs (B.A i) (S i) ((B.path i).vec v)) :
    ∃ T, Runs B.book T v ∧ Publishes B.bup F S T := by
  let g (t) (i) := DMap.mk ((S i).obj t)
  have printing := stock.inPrint
  have run (t) (i) (hi : Runs (B.A i) (S i) ((B.path i).vec v)) {w} (hw : w ∈ (B.M i).ctube) :
      (B.A i).P.Quotes (B.A i).P (g t i).obj w (glide ((B.path i).vec v) t w) 1 :=
    (Chart.Quotes.mk_iff _).mpr (runs_iff.mp hi t _ hw)
  have band t : B.SendBand B id (g t) := by
    apply Catalog.SendBand.of_sends tendsto_id (c := 0 + 4 * d)
    filter_upwards [stock.lot, s] with i lot hi
    have a := (B.M i).base_mem
    have b := (glide_tube (t := t) (v := (B.path i).vec v)).mpr a
    have e := (run t i hi ((B.M i).tube_subset_ctube a)).shows lot.bench lot.bench a b
    exact e.sends.trans (lot.bench.disp b a).sends
  have send t {z} (hz : z ∈ L.ctube) :
      B.Send B id (g t) z (glide v t z) 1 := by
    apply Catalog.Send.of_quotes tendsto_id one_pos
      (t := fun _ => 1) tendsto_const_nhds (Eventually.of_forall fun _ => mul_comm _ _)
    filter_upwards [stock.lot, s] with i lot hi
    rw [glide_route]
    exact run t i hi (lot.safe.maps_closed hz)
  have grants t : B.bup.Admits B.bup id (g t) :=
    (send t (L.tube_subset_ctube L.base_mem)).admits printing printing
      (L.tube_subset_ctube L.base_mem) (glide_tube.mpr L.base_mem) (band t)
  obtain ⟨T, p⟩ := engrave printing.valid (catalog_durable B) f grants
  exact ⟨T, runs_iff.mpr fun t _ hz => (Chart.Quotes.mk_iff _).mp
      ((send t hz).quotes printing printing hz (glide_ctube.mpr hz) (p.via t)), p⟩

theorem engraving_of_book : EngravingLaw where
  engrave {ι κ L K V p} l {v S} s := by
    obtain ⟨F, f⟩ := S.toRay.reel
    obtain ⟨T, r, t⟩ := publish (V.deferCat L p) l.stock (S := fun _ => S) (v := v)
      (F := fun _ => F) (fun _ => f) (Eventually.of_forall fun _ => s)
    obtain ⟨G, e, g⟩ := t.viaD
    have q := @tie ℕ UFrame.omega V.C V.stable (V.deferCat L p).bup F G e
      (V.delay L p) (V.exec_delay L p)
    exact ⟨T, ⟨r, f.tracks g _ q, t.trace⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
