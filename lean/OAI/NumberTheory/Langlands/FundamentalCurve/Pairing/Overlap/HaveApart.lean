module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rider
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Apart

/-!
# Physical separation interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections
open scoped Ac
open Shadow

/-- Criterion for hereditary sharpness. -/
class HaveApart : Prop where
  apart {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} [W.Laws]
      {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}
      {R : Arith}
      (h : F.Good s) (r : Rider W R) (hr : r.Reads) (ht : r.Tensorial)
      (w v : P.Word) (hd : Disjoint w.rows v.rows)
      {p : Mor w.obj w.obj → Prop} {q : Mor v.obj v.obj → Prop}
      {f : IsoA w.obj w.obj} {g : IsoA v.obj v.obj}
      (hf : Admits p f) (hg : Admits q g)
      (sep : ∀ a b, p a → q b → r.Foreign a b)
      {x y : d.Rˣ} (hx : F.put w f.hom = x) (hy : F.put v g.hom = y) :
      F.Apart s x y

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
