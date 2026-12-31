module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Summer
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Space
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Climate

/-!
# Climate terms of carriage

Summertime terms on a common space of weights across scopes. An average receipt
exists for every mask of positive measure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open ArithmeticShtukas Mountain Stitch Mizzle MGL

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

def Space.climate : Climate (Offset S.n F) S.Space where
  shift u := ((shift u).toContinuousLinearEquiv : S.Space →L[ℂ] S.Space).restrictScalars ℝ
  one w := one_smul (Offset S.n F) w
  stack u v w := (mul_smul u v w).symm
  continuous _ := continuous_id.smul continuous_const

lemma Space.climate_shift (u : Offset S.n F) (w : S.Space) :
    (climate S).shift u w = u • w := rfl

def outlook (A : Set (AutoSpace S.n F)) (V : Set (Offset S.n F)) :
    Terms (Worth.Mask S) S.Space where
  grid := S.summerGrid
  deg := 2*S.clock.totalDim
  domain := {τ | τ.Sold S V}
  ok := Set.univ
  avg Ω w v := Mean Ω (fun u => u • w) v
  light := {w | ∀ d ∉ A, w.val d = 0}

lemma outlook_avg (A : Set (AutoSpace S.n F)) (V : Set (Offset S.n F))
    (Ω : Worth.Mask S) (pos : 0 < (Offset.Haar S.n F S.b).real Ω) :
    ∃ v, (Space.climate S).Average Ω v ∧ ∀ w, (S.outlook A V).avg Ω w (v w) := by
  have : ∀ w : S.Space, ∃ v, Mean Ω (fun u => u • w) v := fun w => by
    obtain ⟨v,_,hv⟩ := Mean.exists_in pos ((Space.climate S).continuous w).continuousOn
      (convex_univ ..) isClosed_univ.isComplete (fun _ _ => Set.mem_univ _)
    exact ⟨v,hv⟩
  choose v hv using this
  exact ⟨v, fun w => (hv w).hull, hv⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
