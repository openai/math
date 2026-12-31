module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Build.BuildDegree

/-!
# Transport by embeddings preserving an axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Build

variable [Backdrop] [B.Valid] [T.Valid] (e : T.Active y) [e.Valid]

variable {i : I} (f : (T.prod I).Emb (T.prod J))
  (hact : ∀ z {X} (p : (T.prod I).pred X), f (T.actAt i z p) = T.actAt y z (f p))
  (hax : ∀ {X} (p : T.unary.pred X), f (T.axis i p) = T.axis y p)

@[instance_reducible]
private def comp (i : I) : T.Active i := ⟨⟨e.base,e.m,e.emb.comp f⟩⟩

include hact hax

omit [Backdrop] [B.Valid] [T.Valid] in
private theorem comp_valid : (comp e f i).Valid where
  base := Realization.Valid.base (e := e.toRealization)
  strong := e.strong
  preserves := e.preserves
  horizontal p := e.horizontal (f p)
  equivariant z p := by
    change e.onWire (f _) = _
    rw [hact]
    exact e.equivariant ..
  axis p := by
    change e.cut (f _) = _
    rw [hax]
    exact e.axis _

include e

theorem transport_d (p : (T.prod I).pred X) :
    T.d y (f p) = T.d i p := by
  have := comp_valid e f hact hax
  rw [← d_cut e]
  exact d_cut (comp e f i) p

theorem transport_sections (A : T.Atlas) [A.Valid] {w} (hw : 0 ≤ w) (p : (T.prod I).pred X) :
    A.sections y hw (f p) = f (A.sections i hw p) := by
  have := comp_valid e f hact hax
  apply (e.model.pair _ _).injective (by simp)
  rw [e.pair_sections]
  exact ((comp e f i).pair_sections A hw p).symm

end Build
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
