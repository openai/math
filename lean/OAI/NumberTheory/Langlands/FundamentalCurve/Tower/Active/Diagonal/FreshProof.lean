module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.BandProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.BandBudget
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal.FreshTrace
public import OAI.NumberTheory.Langlands.FundamentalCurve.FreshCollision
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
import OAI.NumberTheory.Langlands.Profile.FiberCrossing
import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-!
# A fresh collision
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter TimeGroup
open scoped Ac

namespace Active.Diagonal

variable {B : Base} [B.Valid] [B.R.Ambient]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [LevelSourceAPI] [KernelAPI] [GammaAPI] [ActiveAPI] [JetLevelAPI]
    [HaveContact] [HaveDiagActual] [TowerCompletionAPI] [HaveAtlas]
    {J : Type} [Finite J] {i y : J} {e : T.Active y} [e.Valid] [e.R.Coherent]
    (d : e.Diagonal) [d.Good]

include d in
theorem fresh_of_halo (hn : Halo T) (hi : i ≠ y) :
    ∃ (X : B.R.N) (p : T.unary.pred X), (B.R.ofN X).Rational p.val ∧
      Ranked.rk p < T.unary.mass X ∧ e.m.IsFresh (e.collision i p p) := by
  obtain ⟨A,_,_⟩ := HaveAtlas.valid T
  obtain ⟨b⟩ : Nonempty (Box (1/50)) := ⟨⟨⟨0,1/50,by norm_num,by simp⟩,1,one_pos⟩⟩
  obtain ⟨w,h⟩ := exists_gt (b.mass + b.mass)
  have hw : 0 ≤ w := by linarith [b.mass_pos]
  have r := A.band_rat b hw
  refine ⟨_, A.unaryKernel hw b.profile, r, ?_, ?_⟩
  · have eq := A.isTape.rankedPackets.codim w hw (b.profile (G := T.K))
    rw [A.mult,one_mul,b.mass_profile,min_eq_right (by linarith [b.mass_pos])] at eq
    rw [(T.axis i).mass_eq,T.mass_prod]
    exact sub_pos.mp (eq.symm ▸ b.mass_pos)
  rw [collision]
  rw [← A.kernel_axis, ← A.kernel_axis]
  obtain ⟨hr,hd⟩ := A.band_budget b e hi hw h
  let q : LieQuotient T.K := ⊥
  let p := (b.profile.crossing b.profile).pull q.proj
  refine d.fresh_trace hi hr ((b.age + b.age) * b.band.upper) p
    ((Profile.continuous_crossing ..).comp (by fun_prop)) p.hasCompactSupport ?_ ?_
  · change p.mass = _
    dsimp only [p]
    rw [hd,A.mult,one_mul,Profile.mass_pull _ _ q.proj_surjective,Profile.mass_crossing,
      Box.moment_profile,Box.mass_profile]
  · intro U hU ζ
    refine ((d.evalLaws ζ).trace
      (((e.clear_iff _).mpr (by rw [A.kernel_axis]; exact T.axis_const hi.symm _)).asRat)
      (A.kernel_rat_active hw e r) _).trans ?_
    simp only [A.kernel_axis]
    have eq := A.band_ultimate hw hn hi q h.le le_rfl (d.addr ζ)
    rw [A.mult,one_mul] at eq
    exact eq

end Active.Diagonal
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
