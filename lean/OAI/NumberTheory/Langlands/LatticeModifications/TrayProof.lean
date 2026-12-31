module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tray
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
public import OAI.NumberTheory.Langlands.AG.Multi
public import OAI.NumberTheory.Langlands.AG.GD.Acyclic.Acyclic
import OAI.NumberTheory.Langlands.AG.GD.CartAcyclic
import OAI.NumberTheory.Langlands.AG.ColoringZariski
import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect

/-!
# Acyclicity of universe trays
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set _root_.CategoryTheory AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [ZeroCast k p] [PerfectRing k p] {n : ℕ} {E : Type}
  (σ : E ≃ E) {w : List (Step n E)} (L : SlotLevel w)


namespace SlotLevel

variable [MarkerAPI p k n E]

lemma branch_spine : Branch (L.spine p k σ) :=
  MarkerAPI.piece_branch L.range

variable [WrapAPI k]

lemma colorable_spine : Colorable (L.spine p k σ) :=
  WrapAPI.colorable (L.branch_spine ..)

lemma cape_closed (α : Type) [Finite α] : IsClosed (L.cape p k σ α) :=
  palette.closed_cap (L.branch_spine ..) _

variable [Finite E] [ChowBM k] [Biv (Space k)] [JetAcyclic p k n E]

lemma acyclic_tray (α : Type) : (L.tray p k σ α).gd.Acyclic := by
  have e : 0 < (L.s : ℕ∞) := (L.range.pos.trans_le L.range.le).trans_le L.room.le
  have := palette.zariski (L.colorable_spine p k σ) α
  exact ((JetAcyclic.acyclic (show 0 < L.s by exact_mod_cast e)).action _).action _

end SlotLevel

variable (n E)

theorem trayAPI [Finite E] [MarkerAPI p k n E] [WrapAPI k]
    [ChowBM k] [Biv (Space k)] [BMLaws (Space k)] [CycleAPI k]
    [JetAcyclic p k n E] :
    TrayAPI p k n E where
  colorable σ _ L := L.colorable_spine p k σ
  wrap σ _ L := WrapAPI.wrap (L.branch_spine p k σ)
  closed _ _ L := L.cape_closed ..
  acyclic _ _ L := L.acyclic_tray ..
  bijective _ _ L := (L.acyclic_tray ..).bijective_op (palette.stable_cap _ _) (L.cape_closed ..)

end OAI.NumberTheory.Langlands.LatticeModifications
