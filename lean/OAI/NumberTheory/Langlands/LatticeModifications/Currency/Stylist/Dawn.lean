module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist.Catwalk

/-!
# The dawn criterion for gauge edges (P4)

We need not represent pencil arrows on canonical wires. It suffices to give
them on the gauged wires and request the usual square at seed: this earns
the edge credential on the unpacked mint (at all spectators).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist

open Pair
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open ActionA

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {y : ActionA E S} {z : (regular S).ModData y F}
variable {C : TriCat.{0}} {I : Type} {v : Album F C I} (u : v.SetUp z d r)

abbrev house : Venue.{0} d r where
  cat := C
  peel := u.shared.peel
  ix := I
  stage := u.stage

variable {ι : Type} {n : ι → ℕ} {p : Panel n} (a : v.Band p)

abbrev canvas : Mosaic (house u).hall p := u.mosaic a

variable (x : Design (canvas u a))

abbrev dawn (i : p.Point) : IsoA (F (x.wire i)) (v.view (a.tile i) v.seed) :=
  (x.twist i).trans (v.read (a.tile i))

def Sunrise : Prop :=
  ∀ t k j i, (dawn u a x (t.pt i)).hom ≫ₐ (a.edge t k j i).app v.seed =
    F.map (x.edge t k j i) ≫ₐ (dawn u a x (t.pt j)).hom

theorem sunrise_square (hm : a.Matches) (sq : Square x) : Sunrise u a x := by
  intro t k j i
  simp only [dawn]
  erw [Mor.seq_assoc, hm t k j i, ← Mor.seq_assoc, sq t k j i]
  exact Mor.seq_assoc _ _ _

/-- A dawn square gives the spectator square, also off-grid. -/
theorem spectator {i j : I} {X Y : S}
    (α : IsoA (F X) (F (v.wire i))) (β : IsoA (F Y) (F (v.wire j)))
    (e : Mor X Y) (t : AT (v.view i) (v.view j))
    (h : (α.trans (v.read i)).hom ≫ₐ t.app v.seed =
      F.map e ≫ₐ (β.trans (v.read j)).hom) (b : S) :
    (A.wr α.hom b ≫ₐ ((u.hall.atom i).run b).hom) ≫ₐ t.app _ =
      F.map (e ▷ₐ b) ≫ₐ A.wr β.hom b ≫ₐ ((u.hall.atom j).run b).hom := by
  let δ : Mor (F (v.wire i)) (F (v.wire j)) :=
    α.inv ≫ₐ F.map e ≫ₐ β.hom
  have move : α.hom ≫ₐ δ = F.map e ≫ₐ β.hom :=
    IsoA.hom_inv_seq _ _
  have seed : (v.read i).hom ≫ₐ t.app v.seed =
      δ ≫ₐ (v.read j).hom := by
    apply α.hom_isIso.cancel_left.mp
    erw [← Mor.seq_assoc, ← Mor.seq_assoc _ δ, move, Mor.seq_assoc (F.map _)]
    exact h
  have hh : (u.stage.first i).hom ≫ₐ t.app u.stage.seed =
      δ ≫ₐ (u.stage.first j).hom := by
    apply ((v.view j).iso u.chair).hom_isIso.cancel_right.mp
    erw [Mor.seq_assoc, AF.iso_hom, ← t.natural,
      ← Mor.seq_assoc, u.chair_eq, Mor.seq_assoc δ, u.chair_eq]
    exact seed
  have ray := u.stage.wire_formula u.stage (t.pre u.stage.cast) δ hh
    u.shared.bank u.shared.gen b
  erw [Mor.seq_assoc, ray, ← Mor.seq_assoc, ← A.wr_seq,
    move, A.wr_seq, A.wr_passive, Mor.seq_assoc]
  rfl

variable {u a x} {s : Pocketlet T r} (hr : Room x s)

theorem sunrise_edge {i j : p.Point} (e : Mor (x.wire i) (x.wire j))
    (t : AT (v.view (a.tile i)) (v.view (a.tile j)))
    (h : (dawn u a x i).hom ≫ₐ t.app v.seed = F.map e ≫ₐ (dawn u a x j).hom) :
    Bus.Edge ((mint hr).lodge.down.bus i) ((mint hr).lodge.down.bus j) e t := by
  intro b
  change (((mint hr).lodge.down.atom i).run b).hom ≫ₐ _ =
    F.map (e ▷ₐ b) ≫ₐ (((mint hr).lodge.down.atom j).run b).hom
  erw [single_read, single_read]
  exact spectator u (x.twist i) (x.twist j) e t h b

theorem sunrise_passes (h : Sunrise u a x) :
    (stamp hr).dress.Passes :=
  fun t k j i => sunrise_edge hr (x.edge t k j i) (a.edge t k j i) (h t k j i)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist
