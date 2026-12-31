module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Curtain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Ticket

/-!
# Spinning a photo
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower ED
open scoped Ac InnerProductSpace

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
    [B.R.TraceKit]

namespace Curtain

variable {s : Stair T} {j : T.high.H.AddMap T.low.H} {d : CarrierDrum T s j}
variable (h : Curtain d) (r : Reach T.high.wire)

variable {I : Type} [Fintype I] (P : Diagram I T.high.H.B)

def spin (d : CarrierDrum T s j) (e : Set T.K) : EndD (dub s.i.toAddMap (dub j P)) :=
  fun W => (d.roll (P W)).filter e

include h r

lemma slides {e} (t : Thin e) : Slides (spin P d e) :=
  fun {_ _} f => (h.toEven.slide (h.valid r) (P.map f) t).symm

lemma compl {e} (t : Thin e) : spin P d eᶜ = other (spin P d e) :=
  funext fun W => (h.valid r (P W)).compl t

def part {e} (t : Thin e) : Part (spin P d e) (dub (d.b e) P) where
  send W := (d.roll (P W)).g e
  natural {_ _} f :=
    (Bundle.map_seq ..).symm.trans ((congrArg _ (h.natural (P.map f) t)).trans
      (Bundle.map_seq ..))
  rat W := (d.roll (P W)).g_rat e
  range W := ⟨_,rfl,(h.valid r (P W)).back_g t⟩
lemma ticket [T.high.WindowDepth] {S : Cof} {y : T.high.height}
    (a : T.low.hScalar.Horizontal (dub j P))
    (b : ∀ e, Thin e → StageFamily T.high (dub (d.b e) P))
    (cell : Set (T.canvas.GroupAt S)) (c : Thin cell)
    (x : I → GaussRat) (v : T.high.height)
    (p : T.high.Photo (dub (d.b (T.canvas.proj S ⁻¹' cell)) P) (GaussRat.toComplex ∘ x) v)
    (hit : ⟪y,v⟫_ℂ ≠ 0) : Nonempty (Ticket s S y (dub j P)) :=
  let t := (Shown.pull c).thin
  ⟨⟨a,h.negative r (P 0),spin P d,fun _ _ => rfl,fun _ => h.slides r P,cell,c,
    _,_,h.part r P t,h.compl r P t ▸ h.part r P t.compl, x,v,p,b _ t.compl,hit⟩⟩
end Curtain
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
