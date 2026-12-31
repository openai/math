module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Jacquard
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Reprint
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Beat on a larger face / transported packet

Syntactic clearance is largely hereditary (`Follow`). Recover
mass from equality of lengths. Compare `Tide.Bridge.ship`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Filter
open scoped Ac Topology

variable {I J : Type} {S T : Finset ℕ} {x y : Qty}
variable {g : J → I} {a b : ℝ}

section One
variable {M : Machine I} {N : Machine J} {s : Station I} {t : Station J}

lemma follow_slots (f : Follow s t g) (S) : Follow (s.onSlots S) (t.onSlots S) g := by
  refine ⟨f.tendsto, f.kits, ?_, ?_, f.batch, f.pad⟩
  · intro c h
    obtain ⟨cs,slot⟩ := Face.mem_onSlots.mp h
    exact Face.mem_onSlots.mpr ⟨f.face cs, slot⟩
  · change (s.F.onSlots S).slots = (t.F.onSlots S).slots
    rw [Face.slots_onSlots, Face.slots_onSlots, f.slots]

variable [Serre.Available.{0}]
variable {p : Lamps M} {q : Lamps N}
variable {X : Batch M.N} {Y : Batch N.N}

structure Cast (g : J → I) (U : UFrame I) (V : UFrame J)
    (p : Lamps M) (q : Lamps N) (X : Batch M.N) (Y : Batch N.N) : Prop where
  code : Reprint V g X Y
  fits : (plank V q).ok (glow q Y)
  length : len _ (meal U p X) = len _ (meal V q Y)

lemma Cast.swell (f : Follow s t g) {v w}
    (h : Calories s p v) (k : Calories t q w)
    (c : Cast g s.U t.U p q X Y) {u m} (e : Swell M s x X u m a) :
    Swell N t x Y (u ∘ g) (m ∘ g) (a * (v x / w x)) := by
  have cl := f.clear c.code e.marked.toClear
  have reg := f.regular c.code e.marked.regular
  have bd := f.badge c.code e.marked.allowed e.marked.badge
  have wh := f.white e.white
  have m := (k.iff_badge (c := a * (v x / w x)) (cl.shoal k.pad.ge reg) wh bd).mpr (by
    rw [mul_assoc, div_mul_cancel₀ _ (k.pos wh).ne', ← h.worthy.price e, c.length]
    exact len_meal c.fits)
  exact ⟨⟨cl, reg, bd, bounded_above m⟩, wh, m⟩

end One

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
variable {l : Lot K I} {k : Lot K J}
variable {X Y : Batch l.M.N} {X' Y' : Batch k.M.N}

theorem castBeat (h : Jacquard l S T x y) (i : Jacquard k S T x y)
    (f : Follow l.hedge.st k.hedge.st g)
    (e : Beat l.M l.hedge.st S T x y a b X Y)
    (u : Cast g l.U k.U l.v.lamp k.v.lamp X X')
    (v : Cast g l.U k.U l.v.lamp k.v.lamp Y Y')
    (w : Cast g l.U k.U l.v.lamp k.v.lamp (X.mul Y) (X'.mul Y')) :
    Beat k.M k.hedge.st S T x y (a * h.rateX i) (b * h.rateY i) X' Y' := by
  obtain ⟨_,_,left⟩ := e.left
  obtain ⟨_,_,right⟩ := e.right
  obtain ⟨_,_,_,both⟩ := e.both
  constructor
  · exact ⟨_, _, u.swell (follow_slots f S)
      h.fabric.left.cal.choose_spec i.fabric.left.cal.choose_spec left⟩
  · exact ⟨_, _, v.swell (follow_slots f T)
      h.fabric.right.cal.choose_spec i.fabric.right.cal.choose_spec right⟩
  · exact ⟨_, _, _, w.swell f h.cal.choose_spec i.cal.choose_spec both⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
