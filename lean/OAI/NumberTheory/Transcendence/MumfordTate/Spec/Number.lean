module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.NFBase
public import OAI.NumberTheory.Transcendence.MumfordTate.G.TheoremG
import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField
import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict

/-!
# Input on number fields from Theorem G
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Deep

noncomputable section
variable [Basics] (g : G.TheoremG)
local notation "s" => algebraMap ℚ ℂ

private def ports : LI s → RI ⊥
  | .hod t => .hod t
  | .et p σ => .et p (resBot σ.val)


omit [Basics] in
include g in
private lemma viaQ {n : Type} [DecidableEq n] [Fintype n] {X : Sys ⊥ n}
    (h : GeometricAt comparisonPP ⊥ X) : Compared (X.restrict ⊤ ports) := by
  intro p
  have c := g.comparison.toResults.comparisonAll X h
  have e : Mono (X.restrict ⊤ ports) p = X.etGroup p := by
    have surj : Function.Surjective (fun σ : GalAt s => resBot σ.val) := by
      intro τ
      obtain ⟨σ, rfl⟩ := resBot_surjective τ
      exact ⟨⟨σ, fun x => by simp⟩, rfl⟩
    exact congrArg zSubgroupClosure (surj.range_comp (X.rho p))
  rw [e, c.etGroup_eq]
  exact c.mt_eq

private lemma q_le :
    Generated s ≤ (GeometricAt comparisonPP ⊥).Weaken ⊤ ports := by
  apply RSys.Pred.generate_le _ ((sysRule _ _).closed.weaken ..)
  rintro n _ _ _ ⟨_, -, -, _, a, rfl⟩
  suffices hs : a.lens.Subquotient ((a.sys comparisonPP ⊥).restrict ⊤ ports) from
    ⟨FI.of n, _, (sysRule ..).geometric_rat a, hs⟩
  refine .of_epi (f := 1) ⟨isRationalPoint_one, isRationalPoint_top _, fun i => ?_⟩
    (fun x => ⟨x, Matrix.one_mulVec _⟩)
  rw [one_mul, mul_one]
  cases i with
  | hod => rfl
  | et p σ =>
    rw [a.lens_et, a.etAt_eq_etTrans p σ .rat]
    rfl


include g

public theorem NFBase.assemblyStep : NFBase where
  compared t := by
    apply AllCompared.finite («s» := algebraMap ℚ ℂ) (Subsingleton.elim ..)
    intro _ _ _ _ hx
    obtain ⟨_, _, hy, hxy⟩ := q_le _ _ _ _ hx
    exact (viaQ g hy).of_gen hxy.generatedBy

end

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
