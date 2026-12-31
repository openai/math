module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cost
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Blocks of carried cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

variable {ι : Type} {V : ι → N}

lemma piled_floor (P : BiproData V) (h) :
    G.c.Piled P (fun i => G.floor h (V i)) (G.floor h P.obj) :=
  ⟨fun _ => G.leads_floor .., fun _ => G.leads_floor ..⟩

lemma leads_shift {A : G.c.Cut X} {f : Mor X Y} {B : G.c.Cut Y}
    (h : G.c.Leads A f B) (t) :
    G.c.Leads (G.shift t A) f (G.shift t B) := by
  rw [Palet.Leads, ← G.shift_map]
  exact G.shift_mono _ h

section
variable [Finite ι]

lemma block_floor (V : ι → N) (h) :
    G.c.block (fun i => G.floor h (V i)) = G.floor h (bipro V) :=
  (G.piled_floor (biproData V) h).value.symm

lemma shift_block (a : ∀ i, G.c.Cut (V i)) (t) :
    G.shift t (G.c.block a) = G.c.block (fun i => G.shift t (a i)) :=
  (show G.c.Piled (biproData V) _ _ from
    ⟨fun i => G.leads_shift ((G.c.block_piled a).incl i) t,
      fun i => G.leads_shift ((G.c.block_piled a).proj i) t⟩).value

def pool (E : N) (a : ∀ i, G.c.Cut (V i)) :=
  G.c.block (fun i => G.c.wr (a i) E)

lemma pool_piled (E) (a : ∀ i, G.c.Cut (V i)) :
    G.c.Piled (biproData _) (fun i => G.c.wr (a i) E) (G.pool E a) :=
  G.c.block_piled _

lemma pool_floor (E) (V : ι → N) (h) :
    G.pool E (fun i => G.floor h (V i)) =
      G.floor h (bipro fun i => V i ⊗ₒ E) := by
  rw [← G.block_floor, pool]; congr 1; funext i; exact G.wr_floor ..

lemma shift_pool (E) (a : ∀ i, G.c.Cut (V i)) (t) :
    G.shift t (G.pool E a) = G.pool E (fun i => G.shift t (a i)) := by
  simp only [pool, G.shift_block, G.shift_wr]

lemma pool_mono (E) {a b : ∀ i, G.c.Cut (V i)} (h : ∀ i, a i ≤ b i) :
    G.pool E a ≤ G.pool E b :=
  G.c.block_le.mpr fun i => G.c.wr_mono (h i)

end

lemma gap_pool [Fintype ι] (E) (a b : ∀ i, G.c.Cut (V i)) :
    gap (G.pool E a) (G.pool E b) = (∑ i, gap (a i) (b i)) * G.rank E := by
  rw [Finset.sum_mul]
  exact ((G.pool_piled E a).gap_eq (G.pool_piled E b)).trans
    (Finset.sum_congr rfl fun i _ => G.c.gap_wr (a i) (b i) E)

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
