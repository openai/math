module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedTransfer
public import OAI.NumberTheory.Langlands.AG.Wrap
public import OAI.NumberTheory.Langlands.AG.EO.Discrete
public import OAI.NumberTheory.Langlands.AG.GD.GDAcyclic

/-!
# Legend on the palette over the path atlas
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set _root_.CategoryTheory AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [ZeroCast k p] [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
  (σ : E ≃ E) {w : List (Step n E)} (L : SlotLevel w)

namespace SlotLevel

abbrev spine := uBranch.pieceProject p k σ w L.a L.t L.l

abbrev world := (uAtlas.action p k σ L.room).gd

abbrev ribbon : (L.world p k σ).Action (L.spine p k σ) :=
  uBranch.pieceRel p k σ L.range L.room

abbrev tray (α : Type) := palette.action (L.ribbon p k σ) α

abbrev cape (α : Type) := palette.cap (L.spine p k σ) α

variable [ChowBM k] [Biv (Space k)]

abbrev Leaves := EO (L.tray p k σ Unit).gd (L.cape p k σ Unit)

end SlotLevel

variable [ChowBM k] [Biv (Space k)]

variable (n E) in
class TrayAPI : Prop where
  colorable (σ : E ≃ E) {w : List (Step n E)} (L : SlotLevel w) :
    Colorable (L.spine p k σ)
  wrap (σ : E ≃ E) {w : List (Step n E)} (L : SlotLevel w) :
    Nonempty (palette.Wrap (L.spine p k σ))
  closed (σ : E ≃ E) {w : List (Step n E)} (L : SlotLevel w) :
    IsClosed (L.cape p k σ Unit)
  acyclic (σ : E ≃ E) {w : List (Step n E)} (L : SlotLevel w) :
    (L.tray p k σ Unit).gd.Acyclic
  bijective (σ : E ≃ E) {w : List (Step n E)} (L : SlotLevel w) :
    Function.Bijective (EO.op (G := (L.tray p k σ Unit).gd)
      (s := L.cape p k σ Unit))

namespace SlotLevel

variable [TrayAPI p k n E]

lemma colorable : Colorable (L.spine p k σ) :=
  TrayAPI.colorable σ L

def wrap : palette.Wrap (L.spine p k σ) :=
  Classical.choice (TrayAPI.wrap ..)

lemma closed_cape : IsClosed (L.cape p k σ Unit) :=
  TrayAPI.closed ..

lemma tray_acyclic : (L.tray p k σ Unit).gd.Acyclic :=
  TrayAPI.acyclic ..

def leafEquiv :
    (L.Leaves p k σ) ≃ₗ[ℚ] Op (locus.incl (L.cape p k σ Unit)) :=
  LinearEquiv.ofBijective EO.op (TrayAPI.bijective ..)

variable [Orientation k] [MarkerOrientation p k n E]
  [JetOrientation p k n E] [ChainOrientation p k n E]

def petal :
    Op (bounded p k σ w L.a).toPt →ₗ[ℚ] (L.Leaves p k σ) :=
  (L.leafEquiv p k σ).symm.toLinearMap.comp <|
    (L.wrap p k σ).focus.comp (uBranch.pd _ _ _)

lemma op_petal (x : Op (bounded p k σ w L.a).toPt) :
    EO.op (L.petal p k σ x) =
      (L.wrap p k σ).focus (uBranch.pd L.t L.l (bounded.ι ..) x) :=
  (L.leafEquiv p k σ).apply_symm_apply _

end OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel
