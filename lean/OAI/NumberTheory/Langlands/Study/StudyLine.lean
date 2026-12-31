module

public import OAI.NumberTheory.Langlands.Study.StudyAlgebra

/-!
# Study on the line

The scalar germs in `Study.line K` are by definition those approximable uniformly
on some neighborhood by perfected rational functions (denominators bounded away
from zero). Thus `RegOn` locally models "completed perfection ... on strict
affinoids" in P1 §H1.6.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Study

open BLine Filter Polynomial

variable (K : Type*) [NontriviallyNormedField K]

/-- Polynomial functions. -/
def poly : Subalgebra K (K → K) :=
  (AlgHom.pi (fun t : K ↦ aeval t)).range

variable {K}

theorem mem_poly {f : K → K} : f ∈ poly K ↔ ∃ p : K[X], (fun t ↦ p.eval t) = f := by
  rfl

theorem id_mem_poly : id ∈ poly K :=
  mem_poly.mpr ⟨X, funext fun _ ↦ eval_X⟩

variable [IsUltrametricDist K] [IsAlgClosed K]

theorem normLimit_poly (x : BLine K) {f : K → K} (hf : f ∈ poly K) : NormLimit x.cn f := by
  obtain ⟨p, rfl⟩ := mem_poly.mp hf
  clear hf
  have h := IsAlgClosed.splits p
  unfold Splits at h
  induction h using Submonoid.closure_induction with
  | one =>
    simp only [eval_one]
    exact ⟨_, tendsto_const_nhds⟩
  | mul p q _ _ hp hq =>
    obtain ⟨_, hp⟩ := hp
    obtain ⟨_, hq⟩ := hq
    simp only [NormLimit, eval_mul, norm_mul]
    exact ⟨_, hp.mul hq⟩
  | mem p hp =>
    rcases hp with (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · simp only [eval_C]
      exact ⟨_, tendsto_const_nhds⟩
    · have hc : Continuous fun y : BLine K ↦ y (-a) :=
        (continuous_apply _).comp continuous_induced_dom
      refine ⟨x (-a), ((hc.tendsto x).comp (tendsto_comap (f := pt))).congr' ?_⟩
      exact Eventually.of_forall fun t ↦ by
        simp [dist_eq_norm_sub]

/-- Study on the Berkovich line. -/
def line (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K] :
    Study K :=
  ofAlgebra Set.univ (poly K) isOpen_univ (fun x _ _ ↦ normLimit_poly x)

@[simp]
theorem line_region : (line K).region = Set.univ := rfl

theorem mem_line_germ {x : BLine K} {f : K → K} :
    f ∈ (line K).germ x ↔ ApproxAt (poly K) x.cn f :=
  mem_ofAlgebra_germ (Set.mem_univ _)

theorem line_regOn_id {V : Set (BLine K)} : (line K).RegOn V id :=
  regOn_ofAlgebra_mem id_mem_poly

/-- Admissibility facts, including expansion for arbitrary boxes (needed for
the chamber comparisons). -/
structure LineFacts (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [IsAlgClosed K] : Prop where
  spot_of_le : ∀ (S : Study K) (x : BLine K), x ∈ S.region →
    id ∈ S.germ x → S.germ x ≤ (line K).germ x → S.Spot x
  admissible : (line K).Admissible
  expandable (b : Box K) : (line K).Expandable b

end OAI.NumberTheory.Langlands.Study
