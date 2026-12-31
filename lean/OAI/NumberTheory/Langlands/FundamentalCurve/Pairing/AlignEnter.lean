module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Aligns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Curve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.RestrictMarker
import OAI.NumberTheory.Langlands.FundamentalCurve.Prove

/-! Carry ordinary alignment from X to C. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions
variable {k : Type} [Field k] [Points k] {K : Kit k} {m : Metering K}

lemma reflect_aligned {C D : Display k} {F : DisplayMap C D}
    {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P] {L : Orders D P}
    (a : L.Reflects F) {X : C.Test} {n} {b : Bunch K.G.Z n}
    {B : Panel K b X.base.unop} {t p}
    (h : Aligned (L.restrict F) X B m t p) :
    Aligned L (F.obj X) B m t p := by
  obtain ⟨s,ρ,pos,f,ap⟩ := h
  refine ⟨s,ρ,pos,f,fun ε he => ?_⟩
  obtain ⟨E,⟨x,c,d,hd,N,hn,u,hu,e⟩,sl⟩ := ap ε he
  exact ⟨E,⟨x,c,d,hd,N,hn,u,a.test hu,e⟩,sl⟩

set_option backward.isDefEq.respectTransparency.types false in
public lemma Aligned.enter [ContinuousConstSMul K.G.Z K.G.Pt]
    (h : K.g.CurveRules K.s) (r : Bool) {t p}
    (a : Aligned (K.g.xOrders K.s) (K.g.origin _) (K.full (K.ord 1)) m t p) :
    Aligned (K.g.yOrders r K.s true) (K.g.board r true _) (K.full (K.ord 1)) m t p := by
  have := h.tubeLaw r
  have e : (K.g.yOrders r K.s true).restrict (K.g.enter r) = K.g.xOrders K.s :=
    Marks.orders_restrict _ (h.laws r true).unary h.single (h.line_enter r)
  rw [← e] at a
  exact reflect_aligned (Marks.orders_reflects _ (h.laws r true).unary) a

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
