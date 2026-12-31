module

public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Sections

/-!
# Properties of tower products (intrinsic interface)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)

/-- Basic conclusions of the products theorem. -/
class ProductLaws : Prop where
  product_valid : T.product.Valid
  continuous (J : Type) [Finite J] : (T.action J).IsContinuous
  mass (J : Type) [Finite J] (X : B.R.N) : (T.prod J).mass X = len B.R.N X
  axis_singleton {J : Type} [Finite J] [Subsingleton J] (j : J)
    {X} (p : (T.prod J).pred X) : ∃ q, T.axis j q = p
  axis_stage {J : Type} [Finite J] (j : J) (L : T.Level) {X} (p : T.unary.pred X) :
    (T.stage j L).mem (T.axis j p) ↔ L.D.sub.mem p.val
  stages_generated {J : Type} [Finite J] (L : J → T.Level) :
    T.stages L = T.product.sub (fun j => T.D.sub.incl.comap (L j).D.sub)
  reindex_iff {I J : Type} [Finite I] [Finite J] (f : I ↪ J) {X} (p : (T.prod J).pred X) :
    (∃ q, T.reindex f q = p) ↔ ∀ y ∉ Set.range f, (T.const y).mem p
  d_axis {J : Type} [Finite J] (y : J) {X} (p : T.unary.pred X) :
    T.d y (T.axis y p) = B.R.wireDeg p.val
  d_reindex {I J : Type} [Finite I] [Finite J] (f : I ↪ J) (i : I) {X}
    (p : (T.prod I).pred X) : T.d (f i) (T.reindex f p) = T.d i p
  d_act {J : Type} [Finite J] (z : J → T.Z) (y : J) {X} (p : (T.prod J).pred X) :
    T.d y (T.act z p) = (TimeGroup.scale (z y) : EReal) * T.d y p
  d_nonpos {J : Type} [Finite J] (y : J) {X} (p : (T.prod J).pred X) :
    T.d y p ≤ 0
  d_eq_zero {J : Type} [Finite J] (y : J) {X} (p : (T.prod J).pred X) :
    T.d y p = 0 ↔ (T.const y).mem p
  fixed {J : Type} [Finite J] (y : J) (z : T.Z)
    {X} (p : (T.prod J).pred X) :
    z.1 ≠ 1 → T.actAt y z p = p → (T.const y).mem p
  sections_greatest (A : T.Atlas) [A.Valid] {J : Type} [Finite J] (y : J)
    {w} (hw : 0 ≤ w) {X} (p : (T.prod J).pred X) :
    IsGreatest { q | A.IsSection y hw p q } (A.sections y hw p)
  sections_const (A : T.Atlas) [A.Valid] {J : Type} [Finite J] (y : J)
    {w} (hw : 0 ≤ w) {X} (p : (T.prod J).pred X) :
    (T.const y).mem (A.sections y hw p)
  sections_reindex (A : T.Atlas) [A.Valid] {I J : Type} [Finite I] [Finite J]
    (f : I ↪ J) (i : I) {w} (hw : 0 ≤ w) {X} (p : (T.prod I).pred X) :
    A.sections (f i) hw (T.reindex f p) = T.reindex f (A.sections i hw p)

attribute [instance] ProductLaws.product_valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- The intrinsic conclusions of the products theorem hold in valid towers. -/
class ProductLawsAPI : Prop where
  laws {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.ProductLaws

attribute [instance] ProductLawsAPI.laws

end OAI.NumberTheory.Langlands.FundamentalCurve
