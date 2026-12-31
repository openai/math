module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.Welcomes
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Coupon transfer by maps totaling the identity
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm

open Pair
open scoped Ac

variable {s : GridShape} {C : TriCat.{0}} {E : Ac.{0}} [Abel E]
  {G : Grid s C E} {X Y Z : C.ac} {f : Mor Z X}
  {I : Type} [Fintype I]
  {S : ∀ l, Sb (G.eval l X)}

theorem via_total (good : G.Good) (w : G.Welcomes)
    (m : G.Mono f) (pos : G.Pos Y) (ran : ∀ l, ((G.eval l).map f).range = S l)
    {U : ∀ l, Sb (G.eval l Y)} (p : I → Mor X Y) (j : I → Mor Y X)
    (total : ∑ i, j i ≫ₐ p i = aid Y)
    (proj : ∀ l i, ((G.eval l).map (p i)).push (S l) ≤ U l)
    (incl : ∀ l i, ((G.eval l).map (j i)).push (U l) ≤ S l) :
    ∃ X, ∃ m : Mor X Y, G.Mono m ∧ ∀ l, ((G.eval l).map m).range = U l := by
  let r i := f ≫ₐ p i
  have le l i : ((G.eval l).map (r i)).range ≤ U l := by
    rw [show r i = _ from rfl, AF.map_seq, Mor.range_seq, ran]
    exact proj l i
  have test (l) {x} (hx : x ∈ U l) (W : Sb (G.eval l Y))
      (h : ∀ i z, ((G.eval l).map f) z = ((G.eval l).map (j i)) x →
        ((G.eval l).map (r i)) z ∈ W) : x ∈ W := by
    rw [← Mor.aid_apply x, ← (G.eval l).map_aid, ← total, AF.map_sum, Mor.sum_apply]
    refine W.sum_mem fun i _ => ?_
    obtain ⟨z,hz⟩ := show ((G.eval l).map (j i)) x ∈ ((G.eval l).map f).range from
      ran l ▸ incl l i (Mor.mem_push.mpr ⟨x,hx,rfl⟩)
    rw [AF.map_seq, Mor.seq_apply, ← hz, ← Mor.seq_apply, ← AF.map_seq]
    exact h i z hz
  have span l : IsLUB (Set.range fun i => ((G.eval l).map (r i)).range) (U l) :=
    ⟨Set.forall_mem_range.mpr (le l), fun W hw _ hx =>
      test l hx W fun i _ _ => hw ⟨i,rfl⟩ ⟨_,rfl⟩⟩
  refine w r U pos (fun _ => m.source) span fun t => ?_
  have ht := good.tests pos t
  refine ⟨by rw [ht.monic.ker, bot_inf_eq], fun k => le_antisymm ?_ ?_⟩
  · rintro x ⟨cyc,hx⟩
    refine test _ hx _ fun i z hz => ?_
    have : (G.edge Z t (k+1)) z = 0 := (m.monic _).eq_zero.mp (by
      rw [← Mor.seq_apply, ← G.edge_natural, Mor.seq_apply, hz, ← Mor.seq_apply,
        G.edge_natural, Mor.seq_apply, Mor.mem_ker.mp cyc, Mor.map_zero])
    obtain ⟨y,rfl⟩ := ((good.tests m.source t).exact k z).mp this
    rw [← Mor.seq_apply, ← G.edge_natural, Mor.seq_apply]
    exact Mor.mem_push.mpr ⟨_,le _ _ ⟨_,rfl⟩,rfl⟩
  · refine le_inf ((Mor.push_le_range ..).trans (ht.exact k).range.le) ?_
    rw [Mor.gc]
    refine (span _).2 (Set.forall_mem_range.mpr fun i => ?_)
    rw [← Mor.gc, ← Mor.range_seq, G.edge_natural]
    exact (Mor.range_seq_le ..).trans (le _ i)

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm
