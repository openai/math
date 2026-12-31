module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Waste
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Grid.SlabGrid
import Mathlib.Tactic.Linarith

/-!
# Latching one output of a kernel
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) {X Y Z : N}

/-- Kernel of d restricted by an output p in S. -/
def latch (d : Mor X Y) (p : Mor X Z) (S : G.Cut Z) :=
  G.comap p S ⊓ G.comap d ⊥

/-- Vacant rank of such a kernel in the ambient. -/
def slack (d : Mor X Y) (p : Mor X Z) (S : G.Cut Z) :=
  G.shortfall (G.latch d p S)

variable {G}

lemma slack_eq (d : Mor X Y) {p : Mor X Z} (hp : G.Full p) (S) :
    G.slack d p S =
      G.shortfall S + G.cost (G.comap p S) d ⊥ / G.W := by
  rw [slack, ← hp.shortfall_comap S, shortfall, shortfall, G.cost_comap,
    ← add_div, sub_add_sub_cancel]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Palet

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

variable {d : Mor X Y} {p : Mor X Z} {H S : G.c.Cut Z} {h τ : ℝ}

variable {G}

lemma latch_slab (hp : G.c.Full p)
    (hh : 0 ≤ h) (hw : h ≤ G.W)
    (test : h*τ ≤ G.c.cost (G.c.comap p H) d (G.floor h _))
    (S) {s} (hs : 0 ≤ s) (le : s+h ≤ G.W) :
    gap ⊤ (G.slab h s S ⊔ H) ≤
      h*(G.rank X - τ) - G.thin h (G.slab h s (G.c.latch d p S)) := by
  let K := G.c.latch d p S
  let B := G.slab h s S ⊔ H
  let M := G.c.comap p B
  have k₁ : G.slab h s K ≤ M :=
    (G.c.map_le p).mp
      ((G.leads_slab ((G.c.map_le p).mpr inf_le_left) _ _).mono le_rfl le_sup_left)
  have k₂ : G.slab h s K ≤ G.c.comap d (G.floor h Y) := by
    rw [← G.slab_bot hs hh le]
    exact (G.c.map_le d).mp (G.leads_slab ((G.c.map_le d).mpr inf_le_right) _ _)
  have t : h*τ ≤ G.c.cost M d (G.floor h _) :=
    test.trans (G.c.cost_mono d (G.c.comap_mono p le_sup_right) le_rfl)
  have eq : gap ⊤ B = gap ⊤ M := by
    unfold M
    rw [← G.c.cost_gap_comap, G.c.cost_gap, hp.eq]
  rw [G.c.cost_comap] at t
  change gap ⊤ B ≤ _ - G.thin h (G.slab h s K)
  rw [eq, G.c.gap_join, top_sup_eq, thin]
  have top := G.thin_top hh hw X
  rw [thin] at top
  linarith only [t, G.c.size_mono (le_inf k₁ k₂), top]

lemma Grid.latch {m} (g : G.Grid m h) (hp : G.c.Full p)
    (test : h*τ ≤ G.c.cost (G.c.comap p H) d (G.floor h _))
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b)
    (cost : G.c.slack d p S ≤ τ + a*b) :
    gap ⊤ (G.slab h (g.atTime a) S ⊔ H) ≤ h*b := by
  have k {s} := latch_slab hp g.pos.le g.bound test S (s := s)
  apply (k (g.atTime_nonneg a) (g.atTime_add ha ha')).trans
  refine g.deficit ha ha' hb _ _ (fun s hs le =>
    sub_nonneg.mp ((gap_nonneg ..).trans (k hs le))) ?_
  rw [Palet.slack, G.c.shortfall_le, G.c.size_top] at cost
  change G.W*G.rank X - G.c.size (G.c.latch d p S) ≤ G.W*(τ+a*b) at cost
  linarith only [cost]

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
