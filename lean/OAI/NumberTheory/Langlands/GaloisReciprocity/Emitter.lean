module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SpotlightDefs
public import OAI.ArithmeticGeometry.Langlands.Marker.Tag.TagPower
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Panel.PanelBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Modulation.Schedule
public import OAI.NumberTheory.Langlands.BlochKato.World
public import OAI.NumberTheory.Langlands.BlochKato.World.Valid
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Kit
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Engine
public import OAI.NumberTheory.Langlands.BlochKato.EngineReplica
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.Base.Regular

/-!
# World and panel alignment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open LinearAlgebra.Langlands.MatrixTape ArithmeticIntersections Packet Mark BlochKato Section Pressure

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {D : Hub}

namespace Glimmer

open LinearAlgebra.Langlands

variable (b : Glimmer D)

/-- Marker register for replica stages. -/
abbrev row (k M : ℕ) := Lab.ofFinite (Fin M → MatrixTape.Shape b.d → D.W k)

/-- Family of raw panels. -/
abbrev Panels {R : Arith} (s : Stock R) [R.Coherent] :=
  (k M : ℕ) → b.J → Score (s.regs.bundle (b.row k M)).Cut

@[instance_reducible]
def Panels.passive {b : Glimmer D} {R : Arith} {s : Stock R} [R.Coherent] (Z : b.Panels s)
    (k M : ℕ) : Panel R b.J :=
  ⟨_, Z k M⟩

variable [E.R.Coherent] {b} (Z : b.Panels s) [HaveMarker]
  (W : World C n B E r s)
  (heat : Heat W.Ext) (d : PosReal)

/-- Alignment at World width n and local pressure estimate. -/
structure Panels.Aligned : Prop where
  basic {M} : 0 < M → (Z.passive n M).Basic
  tag {M} : 0 < M → (Z.passive n M).ByTag b.mark n
  bound {ε} : 0 < ε → Bound b.m (b.m.schedule b.ℓ b.k b.sharp ε)
    (panelCosts E s.spindle Z.passive)
  align {M} (h : 0 < M) (g : b.J) (p : Mark.Place (b.row n M)) (t : ℝ) :
    W.fresh.emb
      (OrderDual.ofDual
        ((heat.ambient.eval p (((b.tag n g).pilot M d).state _)).val.ge t)) =
      W.marker.putCut p ((Z n M g).gt (-t))

end Glimmer

/-- Emitter price criterion. -/
class Emitter : Prop where
  paid [Annuli.Pricer] [HaveMarker] [Fam.BasicAPI]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {n : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
    {s : Stock E.R} {D : Hub} {S : Roll K}
    {W : World C n B E r s} [E.Regular] [E.R.Full] [E.R.Ambient]
    (hn : 0 < n) (hc : C.Quality D.ℓ)
    (hw : W.Valid S) (hs : s.spindle.Valid E.pal Set.univ 1)
    {b : W.Booth (C.surface S n)} {heat : Heat W.Ext}
    (hk : (b.kit heat).Valid) (d : PosReal)
    (flash : ∀ a : Glimmer D, a.Valid → ∃ Z : a.Panels s, Z.Aligned W heat d) :
    Paid D ((b.kit heat).engine.repl d)

end OAI.NumberTheory.Langlands.GaloisReciprocity
