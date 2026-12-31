module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Fit.Outfit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineSend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# Lifting out of a scene
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
    {L M : T.Level} {a b : Mode} {S : Scene x L a} {U : Scene y M b}
    (m : Move T x y)

variable [Spectrum T] [LineLiftAPI]

namespace Scene

/-- Target with cut and label data read over a second diagonal. -/
theorem Fit.lift (h : S.Fit)
    {r : T.Active y} [r.Valid] (c : r.Diagonal) [c.Good]
    {R : Arith} (G : TFun B.R.N R.B)
    (j : (S.R.wireOver S.F).Emb (R.wireOver G)) (line : Label x L a → R.UnitForm)
    (deg : ∀ {X} (E : LineExpr (Label x L a) X) (p : (S.bundle X).Cut),
      (E.eval G.toAF line).d (j p) =
        (express c (m.pat ∘ Label.pat) E).d (r.cut (m.emb (S.see p)))) :
    ∃ f : BasedTMap S.F G,
      (∀ {X} (p : (S.bundle X).Cut), f.cut p = j p) ∧
      (∀ i, f.unitForm (S.line i) = line i) ∧
      (∀ X, R.deg (f.c X) = m.factor * S.R.deg X) ∧
      (∀ X, R.rank (f.g X) = S.R.rank X) := by
  obtain ⟨e,d,g,he,hd,w⟩ := h.lit

  have k : LineExpr.Scales S.F.toAF G.toAF j.toHom S.line line m.factor := by
    intro X E p hp
    rw [deg,refracts d c m Label.pat E,
      ← w.cut,express,Function.comp_def,← g.sendForm_line w.line,g.d_sendForm w.cutExact,
      EReal.coe_mul,EReal.coe_toReal ((E.eval S.F.toAF S.line).d_ne_top p) hp]
  obtain ⟨f,q,u,hf⟩ := LineLiftAPI.lift S.F G j.toHom S.line line h.generates k
    (fun _ _ => j.app_cyl _)
  have := BasedTestAPI.proved
  have hr : f.ScalesRank 1 := by
    refine BasedTestAPI.scales_rank f.toBasedAddMap h.generates.generic ?_
    intro X p
    rw [one_mul,q p]
    exact j.rk_app _
  exact ⟨f,fun p => q p, u, fun X => by simpa using hf X, fun X => by simpa using hr X⟩

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
