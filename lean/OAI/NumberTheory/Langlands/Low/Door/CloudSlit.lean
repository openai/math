module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Slit
public import OAI.NumberTheory.Langlands.Low.Door.WindowNotch

/-!
# Slit dictionary on a cloud door
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands

open LatticeModifications Emission Stamen Cloud

variable [Wires.ExtensionKit.{0,0}] {A : Cloud} [A.Central] [QLinear A.C]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] {F : TFun A.center.N (FB C)}
  (L : Door A.center F) {w W : ℝ}

lemma slit_normalized {I : Type} [Serre.Available.{0}] (U : UFrame I)
    (hw : 1 ≤ w) (h : w ≤ W) :
    CloudYears.slit U (fun _ => A) (Cloud.normalize w) (Cloud.normalize W) ∈ L.window.slits W U := by
  have hd : (Cloud.normalize W).val - (Cloud.normalize w).val = W - w := by
    have hw' := zero_lt_one.trans_le hw
    rw [normalize_pos (hw'.trans_le h), normalize_pos hw']
  unfold CloudYears.slit
  rw [hd]
  exact L.slit U hw h

end OAI.NumberTheory.Langlands.Low.Door
