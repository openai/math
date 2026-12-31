module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageOrbit
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowLoci
import OAI.NumberTheory.Langlands.FundamentalCurve.StagePencil
import OAI.NumberTheory.Langlands.FundamentalCurve.CurveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Discovery
import OAI.NumberTheory.Langlands.FundamentalCurve.RigidTest

/-! # Assembly at a level -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Ground Context _root_.Filter

private theorem escaping (G : Ground) [G.Places] [G.OrbitRules] :
    ∃ γ : Ultrafilter G.Far, γ.toFilter ≤ Far.escape G := by
  have sur : Function.Surjective (Far.prime (G := G)) := by
    intro p
    obtain ⟨x,hx⟩ := OrbitRules.surjective (G := G) (some p)
    obtain ⟨z,h,e⟩ := (OrbitRules.time_finite x p hx (Real.log p.val)).mpr ⟨1,by simp⟩
    exact ⟨⟨p,x,z,hx,e,h⟩,rfl⟩
  have : (Far.escape G).NeBot := NeBot.comap_of_surj inferInstance sur
  exact exists_ultrafilter_iff.mpr ‹_›

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) [L.CompactLaws] [L.CoreScores] [L.Table] [L.score.Gates B.model]

local notation "loci" => Shadow.Stage.Loci (L.game.stage (free _ 1)) 1 L.score
local notation "scalar" => L.score.ScalarTest B.model

theorem stack_build (h : loci) (s : scalar) : L.StackFacts :=
  letI : Nontrivial L.game.model.R := L.score.nontrivial
  let o := L.operators
  let y := o.singleRules
  { stackRigid := o.single_stage.rigid s
    singleRules := y
    stackDetects := o.single_detects
    stackUnary :=
      ⟨o.single_detects.toClassifies, Game.single_spectrum o y h⟩
    stackSigns := o.single_localizes.signs y.single_chart.regular.auto }

variable [L.ground.Geometry] [L.game.GraphRules]

theorem curve_build (h : loci) (s : scalar) (t : L.game.Triple L.score) :
    L.CurveFacts := by
  have o := L.operators
  obtain ⟨_,e⟩ := escaping L.ground
  have y := Game.build o t e
  exact {
    curveRigid := Game.rigid o s
    curveRules := y
    lineDetects := y.line_detects o
    lineUnary := fun res sep =>
      ⟨(y.line_detects o res sep).toClassifies, Game.line_spectrum o y h res sep⟩ }

theorem recovery_build [L.ground.LambdaRules] [L.CurveFacts] [L.FarRules]
    [HaveCalibration] : L.RecoveryFacts := by
  have o := L.operators
  have y := L.curveRules
  have z := L.hasHorizon
  obtain ⟨β,g⟩ := HaveCalibration.exists_germ
  obtain ⟨γ,e,k⟩ := z β g
  have esc : γ.toFilter ≤ Far.escape L.ground := map_le_iff_le_comap.mp (by
    change (γ.map _).toFilter ≤ _
    rw [e]
    exact g.1)
  exact {
    doubleDetects := o.double_detects esc k
    planeDetects := y.plane_detects o esc k
    calibrates := fun res sep => {
      toPatternLaws := y.laws res sep
      line := L.lineUnary res sep
      probe := fun _ => y.probe o z
      orbit := inferInstance
      intersection := inferInstance
      calibration := inferInstance
      zero := LambdaRules.zero } }

end Tower.Level

open Shadow

public theorem Game.OperatorRules.unit_tangents {k : Type} [Field k]
    {G : Ground} {g : Game G k} {A : Arena G} {s : Scores A g.R}
    [s.Play g.model] [Nonempty A.Pt] (h : g.OperatorRules s)
    {c} (x : g.Chart c) (hx : ∀ a p, IsUnit (s.tan p (g.read a x))) :
    IsUnit x := by
  refine h.unit x fun a => ?_
  obtain ⟨u,e⟩ := s.isUnit_of_tan ((h.strict x a).strictAt _) (hx a (Classical.arbitrary _))
  have t : s.Strict ↑u := e.symm ▸ h.strict x a
  rw [← e]
  exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul, (s.unit _).rat t.rat,
    fun p => ((s.strictAt_inv_iff (t.strictAt p)).mpr (e.symm ▸ hx a p)).ok⟩

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) [L.CoreScores] [L.Table]

public theorem constant_clear {c : Context L.ground.Z} (hc : 0 < c.n) (I x)
    (hx : x ∈ B.model.onWord I) (k : L.score.Clear x) :
    (fun _ => x) ∈ (L.game.stage c).bg I := by
  obtain ⟨v,hv⟩ := B.pool.exists_word I
  rw [← hv] at hx ⊢
  obtain ⟨f,rfl⟩ := L.frame_good.exists_put v hx
  exact L.hasClear hc v f ((L.frame_good.pres v).clear_iff.mp k)

variable [L.CompactLaws] [B.model.Pencils] [L.Supply]

public theorem span_top_tan {ι : Type} [Fintype ι]
    {c : Context L.ground.Z} (hc : 0 < c.n)
    (f : ι → L.game.Chart c)
    (cov : ∀ a p, LeftCover (fun i => L.score.tan p (L.game.read a (f i)))) :
    Ideal.span (Set.range f) = ⊤ :=
  Stage.span_eq_top_of_cover (L.game.stage c) L.diffuse
    (fun _ => L.constant_clear hc _) (fun a x => L.operators.strict x a)
    (fun x => L.operators.unit_tangents x) f cov

private theorem triple : L.game.Triple L.score := by
  intro I f h c
  have eq := L.span_top_tan (Nat.succ_pos _) f (fun a p => by
    obtain ⟨i,k⟩ := c a p
    exact LeftCover.of_unit _ (i := i) k)
  exact top_unique (eq.ge.trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr h)))

private theorem single_loci [L.ExtraScores] [HaveLoci] [L.score.ColumnTest B.model] [L.score.Gates B.model] :
    Stage.Loci (L.game.stage (free _ 1)) 1 L.score :=
  letI : Scores.Play B.model L.score := inferInstance
  HaveLoci.loci _ _ _ L.operators.single_localizes
    (L.frame_good.hasDiffuse L.diffuse _ (L.hasClear (Nat.succ_pos _)) _)

omit [L.Table] [L.CompactLaws] [B.model.Pencils] [L.Supply] in
private theorem scalar_test [L.ExtraScores] : L.score.ScalarTest B.model :=
  fun x t _ _ d hx hy => L.pureScalar x t.rat _ _ hx hy d

end Tower.Level

open Tower.Level

public theorem HaveCurve.of_deps [HaveGeometry] [HaveGame] [HaveLevelScores]
    [HaveLevelContact] [HavePrimeDistribution] [HaveLoci] [HaveColumnTest]
    [HaveUnaryGates] [HaveSupply] [HaveExtraScores] :
    HaveCurve where
  groundOrbits L := L.orbitRules
  stackFacts L _ := L.stack_build L.single_loci L.scalar_test
  curveFacts := full.curve_build full.single_loci full.scalar_test full.triple

public theorem EnoughCurve.of_deps [HaveCurve] [HaveHorizon] [HaveCalibration] [HaveUnaryGates] :
    EnoughCurve where
  recoveryFacts := full.recovery_build

end OAI.NumberTheory.Langlands.FundamentalCurve
