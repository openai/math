module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Peeler
import OAI.NumberTheory.Langlands.LatticeModifications.TandemProduct
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.SlotMult

/-!
# Basic properties of fusion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}
variable {p : Lamps M} {S T : Finset ℕ} {x y : Qty}
variable {X Y X' Y' : Batch M.N} {a b : ℝ}

/-- Background split-slot and glow hypotheses used throughout. -/
structure Fabric (s : Station I) (p : Lamps M) (S T : Finset ℕ) : Prop where
  left : Peeler s p S T
  right : Peeler s p T S
  bright : ∀ᶠ i in s.U.f, (p i).Bright

theorem Fabric.flip (h : Fabric s p S T) : Fabric s p T S :=
  ⟨h.right, h.left, h.bright⟩

theorem Fabric.pad (h : Fabric s p S T) : s.pad = 0 := by
  obtain ⟨_, k⟩ := h.left.cal
  exact k.pad

theorem Fabric.tandem (h : Fabric s p S T) (l : Swarm (s.onSlots S) x X)
    (r : Swarm (s.onSlots T) y Y) : Tandem s p S T (x+y) (X.mul Y) :=
  h.left.mul h.right l r

theorem Fabric.room (h : Fabric s p S T) (l : Swarm (s.onSlots S) x X) :
    HasRoom s.U p X := by
  obtain ⟨_, k⟩ := h.left.cal
  exact k.hasRoom l


theorem Fabric.rbound (h : Fabric s p S T) (l : Swarm (s.onSlots S) x X) :
    ∃ d, ∀ᶠ i in s.U.f, (M.bench i).rank (M.value X i) ≤ d := by
  obtain ⟨_, k⟩ := h.left.cal
  exact k.rank_bound (k.hasRoom l)

theorem Fabric.iso (h : Fabric s p S T) (l : Swarm (s.onSlots S) x X)
    (r : Swarm (s.onSlots T) y Y) : ∀ᶠ i in s.U.f, (fusion M X Y i).IsIso :=
  h.left.solo.mult h.left.sep l.toShoal.staysSlots r.toShoal.staysSlots

theorem Fabric.lined (h : Fabric s p S T) (l : Swarm (s.onSlots S) x X)
    (r : Swarm (s.onSlots T) y Y) : Lined s.U p (fusion M X Y) where
  fit := h.room l
  fitY := h.flip.room r
  fitZ := (h.tandem l r).holds
  iso := (h.iso l r).mono fun i hi => (p i).eval.map_isIso hi

theorem Beat.lined (h : Fabric s p S T) (e : Beat M s S T x y a b X Y) :
    Lined s.U p (fusion M X Y) := by
  obtain ⟨_, _, l⟩ := e.left
  obtain ⟨_, _, r⟩ := e.right
  exact h.lined (l.swarm h.pad.ge) (r.swarm h.pad.ge)

variable [Serre.Available.{0}]

theorem Beat.lenX (h : Fabric s p S T) (e : Beat M s S T x y a b X Y) :
    0 < len _ (meal s.U p X) ↔ 0 < a := by
  obtain ⟨_, k⟩ := h.left.cal
  obtain ⟨_, _, l⟩ := e.left
  exact (k.worthy.price l) ▸ mul_pos_iff_of_pos_right (k.pos l.white)


theorem Beat.lenY (h : Fabric s p S T) (e : Beat M s S T x y a b X Y) :
    0 < len _ (meal s.U p Y) ↔ 0 < b := by
  obtain ⟨_, k⟩ := h.right.cal
  obtain ⟨_, _, l⟩ := e.right
  exact (k.worthy.price l) ▸ mul_pos_iff_of_pos_right (k.pos l.white)

theorem Beat.lenX_eq (h : Fabric s p S T) (e : Beat M s S T x y a b X Y)
    (e' : Beat M s S T x y a b X' Y') :
    len _ (meal s.U p X) = len _ (meal s.U p X') := by
  obtain ⟨_, k⟩ := h.left.cal
  obtain ⟨_, _, l⟩ := e.left
  obtain ⟨_, _, r⟩ := e'.left
  exact (k.worthy.price l).trans (k.worthy.price r).symm

theorem Beat.lenY_eq (h : Fabric s p S T) (e : Beat M s S T x y a b X Y)
    (e' : Beat M s S T x y a b X' Y') :
    len _ (meal s.U p Y) = len _ (meal s.U p Y') := by
  obtain ⟨_, k⟩ := h.right.cal
  obtain ⟨_, _, l⟩ := e.right
  obtain ⟨_, _, r⟩ := e'.right
  exact (k.worthy.price l).trans (k.worthy.price r).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
