module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compress
public import OAI.NumberTheory.Langlands.ShadowLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Interchange
public import OAI.NumberTheory.Langlands.DiffusePencil
import OAI.NumberTheory.Langlands.FreshArrow
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.BaseBasic

/-!
# Wire stock for strict frames
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

/-- Enough wires. -/
public class Stock : Prop where
  any_rank (r : ℝ) (hr : 0 ≤ r) : ∃ X, (L.wire X).rank = r
  fit_wire (A : L.H.Bundle) (X : B.R.NG) (h : A.rank = (L.wire X).rank) :
    ∃ S, (L.wire S).rank = 1 ∧ L.FitsWire A X S
  diffuse_spect :
    ∃ Z, (L.wire Z).rank = 1 ∧ ∃ t : Mor (L.wire Z).inB (L.wire Z).inB, t.Diffuse

variable [SecondCountableTopology T.K]

public theorem size_wire (X : B.R.NG) : L.wires.size X = (L.wire X).rank :=
  (B.R.rkNG_aid X).trans (L.wire_rank X).symm

public theorem stock (hc : L.Compress) [L.wires.Interchange]
    (hd : ∃ X : B.R.N, B.R.rank (B.R.nGen X) = 1 ∧ ∃ f : Mor X X, f.Diffuse) :
    L.Stock where
  any_rank _ hr := by
    obtain ⟨X,h⟩ := L.wires.exists_size hr
    exact ⟨X,(L.size_wire X).symm.trans h⟩
  fit_wire A X h := by
    obtain ⟨S,e,v⟩ := hc.fit A X (h.trans (L.wire_rank X))
    exact ⟨S,(L.wire_rank S).trans e,v⟩
  diffuse_spect := by
    obtain ⟨Z,hZ,t,h⟩ := hd
    exact ⟨Z,(L.wire_rank Z).trans hZ,_,preserves_diffuse (L.horiz false).F h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
