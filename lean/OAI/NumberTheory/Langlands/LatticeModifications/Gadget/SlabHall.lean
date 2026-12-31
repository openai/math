module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Grid.SlabGrid
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.SlabRect
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Offer
public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# From Hall estimates in early slabs to the full window
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)
variable {ι : Type} [Fintype ι] {A B : ι → N}
variable {E : N}

/-- Hall estimate in full window. Error per unit width. -/
@[expose] def Pays (f : Mor (X ⊗ₒ Y) Z)
    (P : G.c.Cut (Y ⊗ₒ E)) (e : ℝ) : Prop :=
  ∀ (D : N), G.rank D = 1 →
  ∀ (U : G.c.Cut (X ⊗ₒ D)) (V : G.c.Cut (Z ⊗ₒ (D ⊗ₒ E))),
    G.Block U P f V → G.c.size U ≤ G.c.size V + G.W * e

/-- Weighted row estimate in full window. -/
@[expose] def PaysRow (f : ∀ i, Mor (A i ⊗ₒ B i) Z) (w : ι → ℝ)
    (P : ∀ i, G.c.Cut (B i ⊗ₒ E)) (e : ℝ) : Prop :=
  ∀ (D : N), G.rank D = 1 →
  ∀ (U : ∀ i, G.c.Cut (A i ⊗ₒ D)) (V : G.c.Cut (Z ⊗ₒ (D ⊗ₒ E))),
    (∀ i, G.Block (U i) (P i) (f i) V) →
      ∑ i, w i * G.c.size (U i) ≤ G.c.size V + G.W * e

variable {G} {a h e : ℝ} {n : ℕ}
open Finset

lemma Grid.paysRow {f : ∀ i, Mor (A i ⊗ₒ B i) Z} {w : ι → ℝ}
    {P : ∀ i, G.c.Cut (B i ⊗ₒ E)}
    (g : G.Grid n h) (hE : G.rank E = 1)
    (ha : 0 ≤ a) (ha' : a < 1)
    (hp : G.SlimRow h f w (fun i => G.slab h (g.atTime a) (P i)) e) :
    G.PaysRow f w P (e + a * G.rank Z) := by
  intro D hD U V hb
  let t := g.atTime a
  have ht : 0 ≤ t := g.atTime_nonneg a
  have point (j : ℕ) :
      ∑ i, w i * G.thin h (G.slab h (j*h) (U i)) ≤
        G.thin h (G.slab h (t + j*h) V) + h*e :=
    hp D hD _ (fun _ => G.slab_slim ..) _ (G.slab_slim ..) fun i => by
      rw [add_comm t]
      exact (hb i).slab (g.lower _) ht _
  have le : t ≤ G.W :=
    (le_add_of_nonneg_right g.pos.le).trans (g.atTime_add ha ha')
  calc
    _ = ∑ j ∈ range n, ∑ i, w i * G.thin h (G.slab h (j*h) (U i)) := by
      rw [sum_comm]; simp_rw [← mul_sum, g.sum]
    _ ≤ ∑ j ∈ range n, (G.thin h (G.slab h (t + j*h) V) + h*e) :=
      sum_le_sum fun j _ => point j
    _ ≤ G.c.size V + (a * G.W) * G.rank Z + G.W*e := by
      rw [sum_add_distrib, g.sum_shift ht, sum_const, card_range, nsmul_eq_mul,
        ← mul_assoc, ← g.eq, G.size_back ht le,
        G.isRank.tensor, G.isRank.tensor, hD, hE, one_mul, mul_one]
      exact add_le_add (add_le_add (G.c.size_mono inf_le_left)
        (mul_le_mul_of_nonneg_right (g.atTime_le ha) (G.isRank.nonneg _))) le_rfl
    _ = _ := by ring

variable {f : Mor (X ⊗ₒ Y) Z} {P : G.c.Cut (Y ⊗ₒ E)}

lemma Grid.pays (g : G.Grid n h) (hE : G.rank E = 1)
    (ha : 0 ≤ a) (ha' : a < 1)
    (hp : G.SlimHall h f (G.slab h (g.atTime a) P) e) :
    G.Pays f P (e + a * G.rank Z) := by
  have q : G.PaysRow (fun _ : Unit => f) (fun _ => 1) (fun _ => P)
      (e + a * G.rank Z) := by
    apply g.paysRow hE ha ha'
    intro D hD U hU V hV hb
    simpa using hp D hD _ (hU ()) V hV (hb ())
  intro D hD U V hb
  simpa using q D hD (fun _ => U) V (fun _ => hb)

lemma Pays.offer [SemiRotorKit.{0,0}] (hp : G.Pays f P e)
    (hr : G.Ready) (hE : G.c.Floats E) :
    G.rank X - e ≤ G.c.offer E P f ⊥ / G.W := by
  obtain ⟨x,hx⟩ := hr.exists_star hE P
  rw [le_div_iff₀ G.pos, hx.offer]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D,U,V,hD,_,_,hb,h⟩ := hx.hall ⊤ f ⊥ hε
  apply le_trans _ h
  rw [G.c.size_top, G.c.size_bot]
  linarith only [hp D hD U V hb]

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
