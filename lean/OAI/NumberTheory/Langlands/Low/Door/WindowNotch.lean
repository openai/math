module

public import OAI.NumberTheory.Langlands.DoorWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window.Notch
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Pleat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.TesterBasic

/-! Cloud-door slits via the central tick -/

public section
namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands

open LatticeModifications Stamen Cloud

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] [QLinear A.C]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {F : TFun A.center.N (FB C)}
  (L : Door A.center F)
  {d W : ℝ}

lemma notch (hd : 0 < d) (h : d ≤ W) :
    L.window.Notch d W (A.scalar (normalize W) (W-d)) where
  compatible := cloud_compatible A _
  reads X := by
    change Reads (A.scalar (normalize W) (W-d)) (d/W) ((A.armor.eye (normalize W)).eval X)
    rw [normalize_pos (hd.trans_le h)]
    exact reads_cloud A (d := ⟨d,hd⟩) h X
  aligned _ _ _ s X :=
    s.reduces_range (A.armor.B.F.map (A.tick (W-d) X))

lemma slit {I : Type} [Serre.Available.{0}] (U : UFrame I) (hd : 1 ≤ d) (h : d ≤ W) :
    beamCast U _ (fun _ => A.scalar (normalize W) (W-d)) ∈ L.window.slits W U :=
  ⟨_,⟨hd,h⟩,_,L.notch (zero_lt_one.trans_le hd) h,rfl⟩

end OAI.NumberTheory.Langlands.Low.Door
