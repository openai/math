module

public import OAI.NumberTheory.Langlands.SGBasic
public import OAI.NumberTheory.Langlands.Meter.Categorical
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# A family of temperature meters on registers

A real meter on each object represented from a symmetric monoidal groupoid, natural,
square-integrable, with tensor product adding independent readings.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands
open scoped SG Ac
open MeasureTheory

variable {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C] {Γ : SG}

@[ext] structure Thermometer (F : SGFun Γ C.core) where
  m (A : Γ) : Meter (Sb (C := C) (F A)) ℝ
  integrable (A : Γ) : Integrable (fun x => x ^ 2) (m A).measure
  natural {A B : Γ} (e : GA A B) : (m A).via (F.map e) = m B
  one : m Γ.one = Meter.const _ 0
  joint (A B : Γ) : (m A).BoxJoint (m B)
  mul (A B : Γ) : m (A ⋄₉ B) = ((m A).tensorAdd (m B)).via (F.mul A B)

end OAI.NumberTheory.Langlands

/-! ## Transport -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Thermometer
open scoped SG Ac
open MeasureTheory

variable {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C] {Γ : SG}
variable {F F' : SGFun Γ C.core} (T : Thermometer F)

private abbrev iso {A B : C.core} (e : GA A B) : IsoA (C := C) A B := e

def pre {Δ : SG} (L : SGFun Δ Γ) : Thermometer (L.seq F) where
  m A := T.m (L A)
  integrable A := T.integrable _
  natural e := T.natural _
  one := by
    change T.m (L _) = _
    rw [← T.natural L.unit, T.one]
    exact Meter.push_const _ _
  joint A B := T.joint ..
  mul A B := by
    change T.m (L _) = ((T.m (L A)).tensorAdd (T.m (L B))).via
      ((iso (F.mul _ _)).trans (iso (F.map (L.mul A B))))
    rw [← T.natural (L.mul A B), T.mul, Meter.via_trans]

def transfer (t : SGNat F F') : Thermometer F' where
  m A := (T.m A).via (t.app A)
  integrable A := by rw [Meter.measure_via]; exact T.integrable _
  natural {A B} e := by
    have h : (iso (F.map e)).trans (t.app B) = (iso (t.app A)).trans (F'.map e) :=
      t.natural e
    rw [← Meter.via_trans, ← h, Meter.via_trans, T.natural]
  one := by rw [T.one]; exact Meter.push_const _ _
  joint A B := Meter.BoxJoint.via _ _ (T.joint ..)
  mul A B := by
    have h : (iso (F.mul A B)).trans (t.app _) =
        ((iso (t.app A)).tensor (t.app B)).trans (F'.mul A B) :=
      t.mul A B
    rw [T.mul, ← Meter.via_trans, h, Meter.via_trans, Meter.via_tensorAdd _ _ (T.joint ..)]

variable {D : Ac} [Abel D] [Measured D] [Tensor D] [TensorMeasured D]

def push (G : TFun C D) (s : G.toAF.Scales 1) : Thermometer (F.seq G.core) where
  m A := (T.m A).push (s.rankHom _)
  integrable A := by
    rw [Meter.measure_push, AF.Scales.scale_rankHom, ENNReal.ofReal_one, one_smul]
    exact T.integrable _
  natural {A B} e := by
    rw [← T.natural e, Meter.push_via]
    rfl
  one := by rw [T.one]; exact Meter.push_const _ _
  joint A B := Meter.BoxJoint.push _ _ (T.joint ..)
  mul A B := by
    rw [T.mul, Meter.push_via, Meter.push_tensorAdd G s (T.joint ..), ← Meter.via_trans]
    rfl

end OAI.NumberTheory.Langlands.Thermometer
