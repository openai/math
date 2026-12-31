module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Fabric
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Spools
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.FusionEdge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral.SlotNeutral
import OAI.NumberTheory.Langlands.LatticeModifications.TandemProduct
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-!
# Paired PM via hard unary spools
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}
variable {p : Lamps M} {S T : Finset ℕ} {x y : Qty}
variable {X Y X' Y' : Batch M.N} {a b : ℝ}

open Tide

/-- Hard edges stay hard after pairing with the opposite slot. -/
structure Coils (s : Station I) (p : Lamps M) (S T : Finset ℕ) (x y : Qty) : Prop where
  wr {X X' Y v n b} (f : Tape M X X') :
    Swarm (s.onSlots S) x X → Swarm (s.onSlots S) x X' →
    Swell M (s.onSlots T) y Y v n b →
    f.Neutral (s.onSlots S) p → Hardy (s.onSlots S) p f →
    Hardy s p (f.wr Y)
  wl {Y Y' X u m a} (f : Tape M Y Y') :
    Swarm (s.onSlots T) y Y → Swarm (s.onSlots T) y Y' →
    Swell M (s.onSlots S) x X u m a →
    f.Neutral (s.onSlots T) p → Hardy (s.onSlots T) p f →
    Hardy s p (f.wl X)

variable [Serre.Available.{0}]

def Neuters (s : Station I) (p : Lamps M) :=
  ∀ {X Y} (f : Tape M X Y),
    HasRoom s.U p X → HasRoom s.U p Y → f.Neutral s p →
    (mealMap s.U p f).IsIso


def Hook (s : Station I) (p : Lamps M) (X Y) (f : Mor (meal s.U p X) (meal s.U p Y)) :=
  ∃ g, mealMap s.U p g = f ∧ g.Neutral s p ∧ Hardy s p g

abbrev CoilRoute (s : Station I) (p : Lamps M) (S T : Finset ℕ) (w : Qty) :=
  Route (meal s.U p) (Hook s p) (Tandem s p S T w)

variable {Z : Type}

/-- Required endpoint kernel transmission. -/
def Clutch (s : Station I) (r : Recipe s.U p Z) (S T : Finset ℕ) (w : Qty) :=
  ∀ {X Y u v m n a b}, Swell M s w X u m a → Swell M s w Y v n b →
    ∀ {i}, CoilRoute s p S T w X Y i →
      ∀ z, i.hom.push (r.k w X z) = r.k w Y z

structure Wound (s : Station I) (p : Lamps M) (S T : Finset ℕ) (x y : Qty)
    : Prop extends Fabric s p S T where
  good : ∀ i, (p i).Good
  neutral : Neuters s p
  coils : Coils s p S T x y
  spin : Spindle (s.onSlots S) p x
  spin' : Spindle (s.onSlots T) p y

variable {r : Recipe s.U p Z} (h : Wound s p S T x y) {t : Region M}
include h


lemma Wound.wr {v n} (e : Swell M (s.onSlots T) y Y v n b)
    (g : Spools (s.onSlots S) p x t X X') :
    ∃ i, CoilRoute s p S T (x+y) (X.mul Y) (X'.mul Y) i ∧
      ChangesX s.U p (fusion M X Y) (fusion M X' Y) i := by
  have k := e.swarm h.pad.ge
  induction g with
  | @edge X X' f x1 x2 neutral hard _ =>
    have d : (f.wr Y).Neutral s p :=
      neutral.wr_disjoint h.good h.left.solo h.left.sep x1.toShoal.staysSlots
        x2.toShoal.staysSlots k.toShoal.staysSlots (h.toFabric.flip.rbound k)
    have m := h.toFabric.tandem x1 k
    have n := h.toFabric.tandem x2 k
    obtain ⟨inv, l, r⟩ := h.neutral _ m.holds n.holds d
    exact ⟨⟨_, inv, l, r⟩,
      .edge m n ⟨_, rfl, d, h.coils.wr f x1 x2 e neutral hard⟩,
      .edge (h.toFabric.lined x1 k) (h.toFabric.lined x2 k)
        (isX_tape f Y (h.neutral f (h.toFabric.room x1) (h.toFabric.room x2) neutral))⟩
  | symm _ ih =>
    obtain ⟨i, m, n⟩ := ih
    exact ⟨i.symm, m.symm, n.symm⟩
  | trans _ _ ih jk =>
    obtain ⟨i, m, n⟩ := ih
    obtain ⟨j, m', n'⟩ := jk
    exact ⟨i.trans j, m.trans m', n.trans n'⟩


lemma Wound.wl {u m} (e : Swell M (s.onSlots S) x X u m a)
    (g : Spools (s.onSlots T) p y t Y Y') :
    ∃ i, CoilRoute s p S T (x+y) (X.mul Y) (X.mul Y') i ∧
      ChangesY s.U p t (fusion M X Y) (fusion M X Y') i := by
  have k := e.swarm h.pad.ge
  induction g with
  | @edge Y Y' f y1 y2 neutral hard use =>
    have d : (f.wl X).Neutral s p :=
      neutral.wl_disjoint h.good h.right.solo h.right.sep y1.toShoal.staysSlots
        y2.toShoal.staysSlots k.toShoal.staysSlots (h.toFabric.rbound k)
    have m := h.toFabric.tandem k y1
    have n := h.toFabric.tandem k y2
    obtain ⟨inv, l, r⟩ := h.neutral _ m.holds n.holds d
    exact ⟨⟨_, inv, l, r⟩,
      .edge m n ⟨_, rfl, d, h.coils.wl f y1 y2 e neutral hard⟩,
      .edge (h.toFabric.lined k y1) (h.toFabric.lined k y2) (isY_tape f X use)⟩
  | symm _ ih =>
    obtain ⟨i, m, n⟩ := ih
    exact ⟨i.symm, m.symm, n.symm⟩
  | trans _ _ ih jk =>
    obtain ⟨i, m, n⟩ := ih
    obtain ⟨j, m', n'⟩ := jk
    exact ⟨i.trans j, m.trans m', n.trans n'⟩


theorem Wound.drifts (k : Clutch s r S T (x+y)) : Drifts s r S T x y where
  moveX e e' := by
    obtain ⟨⟨_, _, l⟩, ⟨_, _, g⟩, _, _, _, w⟩ := e
    obtain ⟨⟨_, _, l'⟩, -, _, _, _, w'⟩ := e'
    have top : BankZone (M := M) s.U (fun _ => ⊤) :=
      Eventually.of_forall fun i => (M.bench i).S.bank_top
    obtain ⟨i, m, n⟩ := h.wr g (h.spin l l' top)
    exact ⟨i, n, k w w' m⟩
  move e e' t ht := by
    obtain ⟨⟨_, _, l⟩, ⟨_, _, g⟩, _, _, _, w⟩ := e
    obtain ⟨⟨_, _, l'⟩, ⟨_, _, g'⟩, _, _, _, w'⟩ := e'
    obtain ⟨i, m, n⟩ := h.wl l (h.spin' g g' ht)
    obtain ⟨j, m', n'⟩ := h.wr g' (h.spin l l' ht)
    exact ⟨i, j, n, n', k w w' (m.trans m')⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
