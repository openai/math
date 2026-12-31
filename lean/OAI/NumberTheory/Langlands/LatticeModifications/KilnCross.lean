module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Hits
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Same
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Rental
import Mathlib.Tactic.Ring

/-!
# Crossing between equivalent multipliers
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

variable {D E : N} {f : Mor (X ⊗ₒ D) (Z ⊗ₒ D)} {g : Mor (X ⊗ₒ E) (Z ⊗ₒ E)}
  {e : ℝ}

namespace Gadget

lemma finds_fee (A R : G.c.Cut X) (B : G.c.Cut Z) :
    G.Finds (G.c.wr A D) f (G.c.wr B D) (G.c.wr R D) e ↔
      gap A R * G.c.rank D -
        G.c.cost (G.c.wr A D) f (G.c.wr B D) +
        G.c.cost (G.c.wr (A ⊓ R) D) f (G.c.wr B D) ≤ e := by
  rw [G.finds_iff, ← G.c.gap_wr A R D, G.c.wr_inf]
  simp only [G.c.gap_def, G.c.cost_comap]
  rw [inf_right_comm]
  ring_nf

variable {G} {A R : G.c.Cut X} {B : G.c.Cut Z}

lemma Finds.cross (h : G.Finds (G.c.wr A D) f (G.c.wr B D) (G.c.wr R D) e)
    (k : G.c.Same f g) :
    G.Finds (G.c.wr A E) g (G.c.wr B E) (G.c.wr R E) e := by
  rw [G.finds_fee] at h ⊢
  rwa [← k.rank, ← k.cost, ← k.cost]

lemma Hits.cross (h : G.Hits (G.c.wr A D) f (G.c.wr B D) e) (k : G.c.Same f g) :
    G.Hits (G.c.wr A E) g (G.c.wr B E) e := by
  rwa [Hits, ← k.cost]

end Gadget

namespace Kiln
variable {G} {a : Band G X} {r : Rail G X} {b : Screen G Z} {n : ℕ}

lemma Plays.cross (h : Plays a b f e) (k : G.c.Same f g) : Plays a b g e :=
  ⟨h.sends.cross k, h.base.cross k⟩

lemma Low.cross (h : Low r b n f e) (k : G.c.Same f g) : Low r b n g e :=
  ⟨h.toPlays.cross k, fun i hi => (h.shifts i hi).cross k⟩

lemma High.cross (h : High r b n f e) (k : G.c.Same f g) : High r b n g e :=
  ⟨h.toPlays.cross k, fun i hi => (h.shifts i hi).cross k,
    fun i hi => (h.detects i hi).cross k⟩

lemma Side.cross (h : Side a b f e) (k : G.c.Same f g) : Side a b g e :=
  ⟨h.toPlays.cross k, h.shifts.cross k, h.detects.cross k⟩

lemma Moves.pair {m : Mor (X ⊗ₒ Y) Z}
    (h : Moves G r b n m e) :
    ∃ z : Spigot (bip Y Y), G.rank z.carrier = 1 ∧
      Low r b n (Palet.plug z.val (X ◁ₐ bip.fst ≫ₐ m)) e ∧
      High r b n (Palet.plug z.val (X ◁ₐ bip.snd ≫ₐ m)) e := by
  obtain ⟨⟨x,hx,u⟩,y,hy,v⟩ := h
  obtain ⟨z,hz,w⟩ := G.c.exists_pair x y hx hy
  exact ⟨z,hz,u.cross (w m).1, v.cross (w m).2⟩

lemma side_zero (ha : a.cut = a.base) (he : 0 ≤ e) :
    Side a b (0 : Mor (X ⊗ₒ E) (Z ⊗ₒ E)) e where
  sends := by rwa [Gadget.Hits, G.c.cost_zero]
  base := by rwa [Gadget.Hits, G.c.cost_zero]
  shifts := by rwa [Gadget.Hits, G.c.cost_zero]
  detects := by
    rw [G.finds_iff, ha]
    exact (gap_nonpos.mpr inf_le_left).trans he

end Kiln
end OAI.NumberTheory.Langlands.LatticeModifications
