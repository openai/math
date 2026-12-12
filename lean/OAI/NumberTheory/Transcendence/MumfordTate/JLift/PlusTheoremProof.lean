module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusWidespread
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AssemblyA
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.TheoremTI
public import OAI.NumberTheory.Transcendence.Deep.Frob.Conclusion
import OAI.NumberTheory.Transcendence.MumfordTate.J.AdelicExpression
import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecRead
import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecSemantics

/-!
# Assembly for JLiftPlus

See Widespread for the effective bound computation on period input.
Here we apply this to expressions in the same way as the adelic
report algorithm (following J.Adelic.Expression and J.External.Proof).
The conclusion itself then follows immediately from Upgrade.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus

open J Effective Deep Groups

variable {K : IntermediateField ℚ ℂ}
  {n : Type} [DecidableEq n] [Fintype n] {X Y : Sys K n}
  {geo : GeoPred} {seed : SysData}

lemma widespread_of (h : X.rhoAdic = Y.rhoAdic)
    {b : ℕ} (hy : Widespread Y b) : Widespread X b where
  crystalline p hp ι := by rw [h]; exact hy.crystalline p hp ι
  unramified p ℓ hne hl ι g hg := by rw [h]; exact hy.unramified p ℓ hne hl ι g hg

lemma task_eq (h : X.IsHom Y 1) : task X = task Y := by
  have ht : X.T = Y.T := funext fun i => Units.ext (by simpa using h.comm i)
  have hρ : X.rhoAdic = Y.rhoAdic := by
    unfold RSys.rhoAdic RSys.rho
    rw [ht]
  exact congrArg eFind (funext fun _ =>
    propext ⟨widespread_of hρ.symm, widespread_of hρ⟩)

lemma periodAlgorithm.algorithm (h : periodAlgorithm geo)
    (a : GeoAlgorithm geo seed) (b : GeoByPeriod geo seed) :
    algorithm seed := by
  eff_intro K _ i e _ inp s X hX
  let e' := e.sub (j := i) s.val
  have h' : e'.Fits (framed X s) :=
    GeoExpr.Fits.eq_6 .. ▸ ⟨X, hX, framed_mono X s⟩
  eff_have : finData i
  · eff_apply GeoExpr.can_index_tag K seed i e eff_fst; eff
  eff_have : e'.input seed
  · unfold e'
    rw [GeoExpr.input, GeoExpr.tag]
    eff_split
    · eff_change finData i; eff
    · eff
  eff_obtain Y hY (fr) := (a.completion) K i e' eff_snd ⟨_, h'⟩
  · eff
  · eff
  eff_have pd : sysPeriodData geo K Y
  · eff_apply (b.of_made) K i Y
    · eff
    · eff
    · eff_use e'
      eff_split
      · eff
      eff_split
      · eff
      · exact hY
  rw [task_eq (a.unique e' h' hY)]
  eff_apply h K i Y
  all_goals eff

lemma periodAlgorithm.exists_bound [NumberField K] [GeneratorInput] (h : periodAlgorithm geo)
    (a : GeoAlgorithm geo seed) (b : GeoByPeriod geo seed) (hx : geo K X) :
    ∃ b, Widespread X b := by
  obtain ⟨rep, hf⟩ := exists_rep_finData n
  have hn := GeneratorInput.numberField K
  have hin := (a.coverage _ _ X hf).mpr hx
  have ha : Can (task X) := by
    eff_apply h K n X
    · eff
    · eff
    eff_apply (b.of_made) K n X
    all_goals eff
  obtain ⟨b, hb, -⟩ := can_eFind_iff.mp ha
  exact ⟨b, hb⟩

open Codec in
lemma algorithm.external [GeneratorInput] {pp : PP}
    (h : algorithm (geoSeed pp)) : external pp := by
  apply Codec.algorithm
  eff_intro x i
  eff_have := Codec.can_unpair x.toProblem.input (.matrix x.i.label x.i.label .rat x.basis.val)
  · eff_apply i
  eff_have p := (Problem.parse pp) x.toProblem
  · eff
  eff_obtain r t ht := p eff_snd
  rw [task_provide]
  rw [show (fun b => (require (Widespread x.target b) (.nat b)).task) = _ from
    funext fun b => (task_require _ _).trans (by rw [task_nat])]
  eff_apply h x.K _ t x.basis x.sys ((ht _).mp x.fits)
  · eff
  · eff
  eff_apply can_GL_of_val
  · eff
  eff_apply decode (.matrix x.i.label x.i.label .rat x.basis.val) <;> eff

open Anchor in
public theorem Theorem.assemblyStep [EtCellPBC.{0}] [SmoothGeneric]
    [SysTheory] [Toolkit] [RegularMu] [RatGenMHS] [Arith.Local.UnramAlgorithm]
    [CellAPI] [GeomAPI] [SchAPI] [Spread.BasicFacts.{0}]
    [RichModels] [AbsoluteComparison] [ComparingModels]
    (hc : PP.ModelCrystalline)
    (a : GeometricAlgorithmTheorem)
    (ti : TheoremTI) (up : Upgrade) : Theorem := by
  have := RichModels.rich comparisonPP
  have := ComparingModels.geo comparisonPP
  have := a.1
  have h := periodAlgorithm_holds comparisonPP (hc _ inferInstance) comparisonPP.realGeo.deRham
  have alg := h.algorithm a.2.algorithm a.2.byPeriod
  refine ⟨?_, up _ ti.2, alg, h, alg.external⟩
  intro _ _ _ _ _ X hx
  exact h.exists_bound a.2.algorithm a.2.byPeriod hx

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus
