module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LimitScope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI

/-!
# Proving directed limit scope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J K : Type} [Finite J] {X : B.R.N}

variable [B.Valid] [T.Valid] [TowerAPI]

private theorem stableLevel (L : T.Level) : T.D.action.Stable (sublevel L) := by
  intro z _ p hp
  change L.D.sub.mem (T.D.sub.incl (T.D.action.act z p))
  rw [← T.D.eval_incl, L.quotient.eval z hp]
  exact L.D.eval_mem ..

private theorem attainedLevel (L : T.Level) : (sublevel L).sys.Attained := by
  have := L.attained
  have := T.complete.attained
  exact (T.D.sub.incl.attainClosed_comap L.D.sub.attainClosed_of_attained).attained

variable [T.ProductLaws]

omit [B.Valid] [T.Valid] [TowerAPI] in
private theorem sublevelEq (L : T.Level) (J : Type) [Finite J] :
    subpower (sublevel L) J = T.stages (fun _ => L) :=
  (ProductLaws.stages_generated _).symm

theorem limitScope [T.SecantLaws] [RankQuotients.{0}] : T.LimitScope where
  toSecantLaws := inferInstance
  stable := stableLevel
  attained := attainedLevel
  sub := sublevelEq
  directed {ι} _ L h := by
    let M := fun i => sublevel (L i)
    have hd : Directed (· ≤ ·) M := by
      have mono : Monotone (sublevel (T := T)) := fun _ _ le _ _ hp => Level.sub_le le hp
      intro i j
      obtain ⟨k,h₁,h₂⟩ := h i j
      exact ⟨k, mono h₁, mono h₂⟩
    have ha (i) : (M i).sys.Attained := attainedLevel _
    dsimp only
    rw [← Sub.attain_iSup_of_directed hd ha]
    have := T.complete.attained
    refine ⟨(RightAct.stable_iSup fun i => stableLevel (L i)).attain,
      (Sub.attainClosed_attain _).attained, ?_⟩
    intro J _
    simp_rw [← sublevelEq]
    have he : Directed (· ≤ ·) (fun i => subpower (M i) J) := by
      intro i j
      obtain ⟨k,h₁,h₂⟩ := hd i j
      exact ⟨k, T.product.sub_mono (fun _ => h₁), T.product.sub_mono (fun _ => h₂)⟩
    rw [← Sub.attain_iSup_of_directed he (fun _ => inferInstance)]
    exact (T.product.sub_attain (fun _ => ⨆ i, M i)).trans
      (T.product.sub_iSup (fun i _ => M i))
  subsecant hv _ _ h _ Q := h.subSecant hv Q
  exists_ul U S := exists_ul U (fun _ => S) (bdd_const _ _)
  uniform h _ _ _ t j hs _ hε := by
    have := T.complete.complete
    exact h.uniform t j hs hε

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
