module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Heat
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Dance
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Roster
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts

/-!
# Tightness from a positive deal: the active test in the left slot

The kernel preservation and funding claims come by taking contributions
from any roster of offers; these are positive at the test and represented by
assemblies on observation at each layer. Assembly spread recovers ranks.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm

open CategoryTheory.Langlands

open Pair Party Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
  {x : Hall S} {y : Hall S}

abbrev GoodBatch (d : Deal y x M) : Prop :=
  ∃ bank, d.batch.Good bank

section
variable {d : Deal y x M} {i i' : y.ix} {e : AT (y.view i) (y.view i')}
  {f : Mor (y.wire i) (y.wire i')}

private theorem matches_of_bus (R : Roster d Ω) (j : x.ix)
    (h : Bus.Edge (y.bus i) (y.bus i') f e) :
    R.Matches (f ▷ₐ x.wire j) (e.app (R.tgt j)) := by
  intro a
  rw [Roster.β, Roster.β, Atom.output, Atom.output, Mor.seq_assoc,
    e.natural, ← Mor.seq_assoc, h, Mor.seq_assoc]

theorem sends_of_bus {bank} (hd : d.Good bank)
    (h : Bus.Edge (y.bus i) (y.bus i') f e) (j : x.ix) (ω : M) :
    (f ▷ₐ x.wire j).Sends (d.ker i j ω) (d.ker i' j ω) := by
  have := hd.left_complete
  obtain ⟨R⟩ := Roster.exists_roster ω hd.left hd.toProper hd.lifts
  rw [← hd.left.scale.faithful_one.sends_iff, ← R.ker, ← R.ker,
    Mor.sends_iff_pull, ← Mor.ker_seq, ← matches_of_bus R j h ω,
    Mor.ker_seq]
  exact Mor.ker_le_pull ..

private theorem cost_eq_mass {bank} (hd : d.Good bank) (i j) :
    maskCost Ω (d.ker i j) ⊤ = d.mass i j Ω := by
  have := hd.left_complete
  obtain ⟨R⟩ := Roster.exists_roster Ω hd.left hd.toProper hd.lifts
  rw [R.cost, R.wake_top, Sb.rk_top]
  exact (R.asm i j).attains

theorem mass_eq_cost (hd : GoodBatch d) (i j) :
    d.mass i j Ω = maskCost Ω (d.ker i j) ⊤ := by
  obtain ⟨_,hd⟩ := hd
  exact (cost_eq_mass hd (one i) (one j)).symm

end

private theorem sat_of_exact {C : Ac} [Abel C] [Measured C] {Z : ℕ → C}
    {e : ∀ k, Mor (Z k) (Z (k+1))} (h : ExactChain e) :
    Saturates (fun k => len C (Z k)) (fun k => rk (e k).range) where
  zero := ((len C).rk_monic h.monic).ge
  succ k := ((len C).rk_add (h.exact k)).ge

section
variable {i : ℕ → y.ix} {e : ∀ k, AT (y.view (i k)) (y.view (i (k+1)))}
  {δ : ∀ k, Mor (y.wire (i k)) (y.wire (i (k+1)))}
  (pass : ∀ k, Bus.Edge (y.bus (i k)) (y.bus (i (k+1))) (δ k) (e k))
  (test : ∀ Z, (∀ a, (y.atom a).Pos Z) → ExactChain (fun k => (e k).app Z))

include pass test

theorem funded {d : Deal y x M} {bank} (hd : d.Good bank) (j : x.ix) :
    Funded Ω (fun k => d.ker (i k) j) (fun _ => ⊤) (fun k => δ k ▷ₐ x.wire j) := by
  have := hd.left_complete
  obtain ⟨R⟩ := Roster.exists_roster Ω hd.left hd.toProper hd.lifts
  apply (sat_of_exact (test _ (R.offers j).pos)).congr
  · intro k
    rw [R.cost, R.wake_top, Sb.rk_top]
  · intro k
    rw [R.cost, Mor.push_top, (matches_of_bus R j (pass k)).range]

theorem square (hy : y.Good) (k : ℕ) :
    δ k ≫ₐ δ (k+1) = 0 := by
  let a := tUnit S
  suffices (δ k ≫ₐ δ (k+1)) ▷ₐ a = 0 by
    apply (tRUnit _).hom_epic.cancel.mp
    rw [← tRUnit_nat, this, Mor.zero_seq, Mor.seq_zero]
  apply hy.scale.faithful_one
  apply ((y.bus (i (k+2))).app a).hom_monic.cancel.mp
  rw [AF.map_zero, Mor.zero_seq]
  change y.real.map ((tRight a).map _) ≫ₐ _ = _
  rw [AF.map_seq, AF.map_seq, Mor.seq_assoc]
  change y.real.map (δ k ▷ₐ a) ≫ₐ y.real.map (δ (k+1) ▷ₐ a) ≫ₐ _ = _
  rw [← pass (k+1) a,
    ← Mor.seq_assoc, ← pass k a, Mor.seq_assoc]
  rw [((test _ (fun b => (hy.atom b).pos a)).exact k).seq_eq_zero, Mor.seq_zero]

end


variable {τ : Type} {dv : τ → ℕ} {p : Panel dv}
  {m : Mosaic y p} {t : p.Test}
variable {d : Deal y x M}

theorem ski [Finite τ] {P : Price y.cat} {b : Budget}
    (pass : m.Passes) (good : (m.raster.screen b).Projects P) (t : p.Test) :
    Ski m t where
  pass := pass t
  exact _ pos := good.good.tests (fun _ => Atom.Pos.sum (fun _ => pos _)) t

namespace Ski
variable (h : Ski m t)
include h

theorem sendsL (hd : GoodBatch d) (a : x.ix) (ω k j i) :
    (m.printArrow t k j i ▷ₐ x.wire a).Sends
      (d.ker (m.tile (t.pt i)) a ω) (d.ker (m.tile (t.pt j)) a ω) := by
  obtain ⟨_,hd⟩ := hd
  exact sends_of_bus (i := one _) (i' := one _) hd (h.pass k j i) (one a) ω

variable (m t)
private abbrev layer (k) (i : t.Layer k) := m.tile (t.pt i)
private abbrev label (k) := pack (layer m t k)
private abbrev δ (k) := spinMat (layer m t k) (layer m t (k+1)) (m.printArrow t k)
private abbrev e (k) :
    AT (y.batch.view (label m t k)) (y.batch.view (label m t (k+1))) :=
  matrixAT (m.edge t k)

variable {m t}

private theorem passLayer (k) :
    Bus.Edge (y.batch.bus (label m t k)) (y.batch.bus (label m t (k+1)))
      (δ m t k) (e m t k) :=
  Bus.edge_sum (fun i => y.bus (layer m t k i)) (fun j => y.bus (layer m t (k+1) j))
    _ _ (h.pass k)

private theorem exactLayer (Z) (pos : ∀ a, (y.batch.atom a).Pos Z) :
    ExactChain (fun k => (e m t k).app Z) :=
  h.exact Z (fun a => pos (one a))

theorem square (hy : y.batch.Good) (k : ℕ) :
    bipro.matrix (m.printArrow t k) ≫ₐ bipro.matrix (m.printArrow t (k+1)) = 0 :=
  Warm.square h.passLayer h.exactLayer hy k

theorem tightL (hd : GoodBatch d) (Ω : M) (a : x.ix) :
    Tight Ω (fun k (i : t.Layer k) => d.ker (m.tile (t.pt i)) a)
      (fun _ _ => ⊤) (fun k j i => m.printArrow t k j i ▷ₐ x.wire a) := by
  obtain ⟨_,hd⟩ := hd
  refine (spin (fun k => splitY (layer m t k) (x.wire a)) ?_ ?_ ?_).mp
    (funded h.passLayer h.exactLayer hd (one a))
  · intro k ω
    exact fans_meet _ _
  · intro k
    exact Fans.top _
  · intro k j i
    exact entryY (layer m t k) (layer m t (k+1)) (m.printArrow t k) (x.wire a) j i

end Ski
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm
