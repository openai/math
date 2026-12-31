module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.PackDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Tax.Identity

/-!
# Appointment inputs for Gauges (P4 pairing)

A buyer has particular representatives on two ordinary grids;
the grid arrows are represented through them,
and likewise ordinary kernel comparisons.
Here the Tax is identity. Choose a pocket only after
seeing these data, to issue the mints.
See Stylist dossier for reading through these representatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist

open Pair
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {v w : Venue.{0} d r}
variable {ι κ : Type} {n : ι → ℕ} {n' : κ → ℕ} {p : Panel n} {q : Panel n'}

structure Design (m : Mosaic v.hall p) where
  wire : p.Point → S
  twist (i : p.Point) : IsoA (F (wire i)) (F (v.hall.wire (m.tile i)))
  edge (u : p.Test) (k : ℕ) (j : u.Layer (k+1)) (i : u.Layer k) :
    Mor (wire (u.pt i)) (wire (u.pt j))

variable {m : Mosaic v.hall p} {m' : Mosaic w.hall q} {M : Type}
  (x : Design m) (y : Design m')

/-- Representative agreement when arrows present on canonical wires. -/
def Square : Prop := ∀ u k j i,
  (x.twist _).hom ≫ₐ F.map (m.printArrow u k j i) =
    F.map (x.edge u k j i) ≫ₐ (x.twist _).hom

abbrev Cuts (M : Type) := ∀ i j, M → Sb (x.wire i ⊗ₒ y.wire j)

/-- Contact kernel identification through buyer gauges.
For gauges on disjoint supports, use `Currency.swivel_once`. -/
def Aligns (c : Deal v.hall w.hall M) (k : Cuts x y M) : Prop :=
  ∀ i j ω, Swivel d (x.twist i) (y.twist j)
    (F.sub (k i j ω)) (F.sub (c.ker (m.tile i) (m'.tile j) ω))

def Room (s : Pocketlet T r) : Prop :=
  ∀ i, d.Supports s.zoneᶜ (x.twist i).hom

-- Same argument as ../Pose/Localize, for grid points rather than Pose labels.
private lemma away [Finite ι] :
    ∃ z : T.Region, T.Tiny z ∧ ∀ s : Pocketlet T r, Disjoint s.zone z → Room x s := by
  classical
  let := Fintype.ofFinite p.Point
  choose f hf hu using fun i => d.exists_tiny (x.twist i).hom
  refine ⟨Finset.univ.sup f, ?_, fun s h i => (hu i).mono ?_⟩
  · exact Finset.sup_induction T.tiny_bot (fun _ h _ => h.sup) (fun i _ => hf i)
  · exact (Finset.le_sup (f := f) (Finset.mem_univ i)).trans
      (le_compl_iff_disjoint_right.mpr h.symm)

theorem exists_room [Finite ι] [Finite κ] (b : T.Bank r) :
    ∃ s, Room x s ∧ Room y s := by
  obtain ⟨z, hz, f⟩ := away x
  obtain ⟨z', hz', g⟩ := away y
  obtain ⟨s, h⟩ := Pocketlet.exists_avoiding b (hz.sup hz')
  exact ⟨s, f s (h.mono_right le_sup_left), g s (h.mono_right le_sup_right)⟩

variable {x y} {s : Pocketlet T r} (hr : Room x s) (hs : Room y s)

abbrev mint (hr : Room x s) : Mint (.id S) (s.shrink v) where
  ix := p.Point
  idx := m.tile
  wire := x.wire
  twist := x.twist
  support := hr

abbrev stamp : (mint hr).Stamp m where
  slot := id
  which := rfl
  arrow := x.edge

lemma issued (h : Square x) : (stamp hr).Issued := h

abbrev deal (c : Deal v.hall w.hall M) (k : Cuts x y M) :
    Deal (mint hr).lodge.down (mint hs).lodge.down M where
  ker := k
  mass i j := c.mass (m.tile i) (m'.tile j)

lemma swivels {c : Deal v.hall w.hall M} {k : Cuts x y M} (a : Aligns x y c k) :
    (mint hr).Swivels (mint hs) (deal hr hs c k) (s.deal c) where
  test i j ω := by rw [Tax.id_liftCut]; exact a ..
  mass _ _ _ := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist
