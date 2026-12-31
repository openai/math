module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.Analysis.Langlands.Energy.MeshAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Model

/-!
# Inputs to casting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open Analysis.Langlands

open ArithmeticIntersections Arith Tower

variable {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]

lemma coherent [HorizontalAPI] : T.high.H.Coherent :=
  (T.high.horiz_good false).coherent

lemma veil [TowerCompletionAPI] : Veil T := by
  intro X p h f
  rw [← T.low.fix_kernel,T.D.fiber.mem_fix]
  exact ⟨h,fun _ _ => f _⟩

lemma rolls [TowerCompletionAPI] [ResolutionAPI false] [BasedLiftAPI false] [BasedTestAPI] :
    Rolls T := by
  have h := Extension.valid_horiz (D := T.high.D) (c := false) (by simp)
  have d := T.complete.scales
  constructor
  · intro z
    refine ⟨?_,fun X => (h.rank d z X).trans (one_mul _).symm, zero_le_one⟩
    exact (T.high.D.translate false z).exactG
  · intro z
    obtain ⟨a,k,l⟩ := (h.translated d z).2
    exact ⟨a,k.le,fun X => by simpa using! l X.obj⟩

lemma meshes [Energy.GeometryAPI] : Meshes where
  supplies K _ _ _ _ _ := (Energy.GeometryAPI.geometry K).thinMesh

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
