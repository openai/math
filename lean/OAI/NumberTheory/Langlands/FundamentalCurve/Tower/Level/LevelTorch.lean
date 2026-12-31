module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Wick
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Torch
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.LWireBasic

/-!
# Lighting with compact window specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Shadow
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) [L.CoreScores]
  [HaveCanSpec] [B.R.IsDense] [B.R.Complete]
  [ResolutionAPI false] [B.R.Spot] [TangentAPI]

theorem lit : Scores.Torch B.model L.score where
  lit {x y i j} a b d hx hy p := by
    have l := frame_good (L := L)
    change L.CompactPt at p
    have rd (w : (show Pool L.wires.Live from B.pool).Word)
        {f} (h : L.score.rat (L.frame.put w f)) :
        L.score.depth (L.arena.inc p) (L.frame.put w f) =
          p.eval.depth (B.R.ofNG w.obj) (B.R.ofNG w.obj) (B.R.ng.map f) := by
      rw [(l.pres w).depth _ ((l.pres w).rat_iff.mp h)]
      change L.arrowDepth p.pt f = _
      rw [arrowDepth, dite_eq_left p.compact]
      rfl
    obtain ⟨u,rfl⟩ := (show Pool L.wires.Live from B.pool).exists_word i
    obtain ⟨v,rfl⟩ := (show Pool L.wires.Live from B.pool).exists_word j
    obtain ⟨f,rfl⟩ := l.exists_put u a
    obtain ⟨g,rfl⟩ := l.exists_put v b
    have m := L.score.mul.rat hx hy
    rw [← l.pair u v d] at m ⊢
    rw [rd u hx, rd v hy, rd _ m]
    have r := ((L.wireRat_iff _).mp ((l.pres u).rat_iff.mp hx)).1
    exact p.eval.bounded_of_tensor (g := B.R.ng.map g) (C := B.R.ofNG v.obj)
      (D := B.R.ofNG v.obj) (B.compact p.label).canSpec r

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
