module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window.SideLit
public import OAI.NumberTheory.Langlands.Cloud.WidenCloud
public import OAI.NumberTheory.Langlands.DoorWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Side
public import OAI.NumberTheory.Langlands.Cloud.WideFeeCloud

/-!
# Doors are open from the side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands

open LatticeModifications Lander Cloud
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] [QLinear A.C]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  {F : TFun A.center.N (FB C)}
  (L : Door A.center F)

lemma pay_faces {d w e : {x : ℝ // 0 < x}} (h : d ≤ w) :
    (L.pay d e).Faces (L.pay w e) (d.val/w) :=
  ⟨A.dialPrefix _ _ _ h,fun _ => rfl⟩

lemma sideOpen : L.window.SideOpen := by
  intro d w e hd le
  change (L.pay (normalize d) (normalize e)).Faces (L.pay (normalize w) _) _
  rw [normalize_pos hd, normalize_pos (hd.trans_le le)]
  exact L.pay_faces le

lemma sideLit : L.window.SideLit := by
  refine ⟨L.sideOpen,?_⟩
  intro d w hd le
  unfold Lander.Window.vEye
  change ∃ s : Bench.Eye.Slide (A.armor.socket (normalize d)).eye
    (A.armor.socket (normalize w)).eye, s.Valid (d/w)
  rw [normalize_pos hd, normalize_pos (hd.trans_le le)]
  exact ⟨_, A.slide_valid (w := ⟨d,hd⟩) (v := ⟨w,hd.trans_le le⟩) le⟩

end OAI.NumberTheory.Langlands.Low.Door
