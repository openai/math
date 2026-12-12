module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.StageSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.WalkProbe
public import OAI.NumberTheory.Transcendence.MumfordTate.M.WalkBasis
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiEval
public import OAI.NumberTheory.Transcendence.Geo.SA.EffPath
public import OAI.NumberTheory.Transcendence.Eff.VectorMatrix

/-!
# Computing monodromy

Given a semialgebraic based loop, pass through the Betti space of
the family over the interval. Both endpoint evaluations are effective;
invert one and follow by the other.
-/

public section

open AlgebraicGeometry Module Matrix
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.Effective

open MumfordTate.M Betti
open scoped StageEff

variable [AnSA] [CellAPI] [FullMapAPI] [StageEff]

@[local effect] private lemma pull :
    Can (ESTAGE S, getE ((S.entersAff S.based).pull ℚ)) := by
  eff_intro' S
  unfold Stage.Enters.pull
  eff

variable [BettiCompute] [StiffGeometry]

@[effect] lemma walk_q :
    Can (ESTAGE S, INPUT p : S.base.Loop,
      getE (S.walk ℚ _ _ S.based p).toLinearMap) := by
  eff_intro' S (p,hp) x
  eff_obtain γ h := hp
  subst p
  let q : C(I, (Sp (Polynomial ℚ)).pt ℂ) :=
    ⟨fun t => Sp.qLine (γ t), by fun_prop⟩
  have h₀ : q 0 = Sp.qLine S.base.anchor :=
    congrArg (fun z => Sp.qLine z.val) γ.source
  have h₁ : q 1 = Sp.qLine S.base.anchor :=
    congrArg (fun z => Sp.qLine z.val) γ.target
  eff_have : baseFamily q
  · eff_apply family_qLine _ (fun t => (γ t).val)
    esa_eff
  eff_have : esaC (0 : I)
  · eff_change esaC (0 : ℝ)
    esa_eff
  eff_have : esaC (1 : I)
  · eff_change esaC (1 : ℝ)
    esa_eff
  eff_obtain v hv : FIND v, (S.entersAff S.based).pull ℚ
      ((S.atChart _).evB ℚ S.r q 0 h₀ v) = x
  · eff_search
    · exact (S.bijective_ev_pull ℚ _ S.based (S.isCart_chartLine _)
        (S.entersAff S.based) q γ.toContinuousMap
        (fun t => (S.at_aff _).qLine) 0 h₀ (.interval _)).2 x
    · eff
    · eff
  rw [← hv, LinearEquiv.coe_coe, S.walk_aff ℚ S.based γ q (.id _) (fun _ => rfl) h₀ h₁ rfl rfl]
  eff

@[effect] lemma monodromy_stage :
    Can (ESTAGE S,
      ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n],
      finData n ⟶ₑ INPUT b : Basis n ℚ (S.hereB ℚ), ALL hb : S.Based b,
      getE (S.monodromy b hb)) := by
  eff_intro' S n b hb p
  eff_search_eq fun M =>
    M.val.map (algebraMap ℤ ℚ) =
      LinearMap.toMatrix b b (S.walk ℚ _ _ S.based p).toLinearMap
  · intro M
    rw [S.eq_monodromy_iff]
    exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩
  · eff
  · eff

end OAI.NumberTheory.Transcendence.Effective
