module

public import OAI.NumberTheory.Langlands.AG.ChowDescent
public import OAI.NumberTheory.Langlands.AG.Space.PointValues
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Gap

import OAI.NumberTheory.Langlands.AG.Op.Kernel

/-! # Universal defect via the false center -/

@[expose] public section
noncomputable section
open CategoryTheory Limits
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

open Langlands
open Langlands.AG Space Op

variable {p : ℕ} {k : Type} [CommRing k]
  {X P C E : Space k} {f : P ⟶ X} {i : C ⟶ X}

variable (p) in
def SingleAway (f : P ⟶ X) (i : C ⟶ X) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p],
  ∀ x : X (CommAlgCat.of k K), x ∉ Set.range i.app → ∃! r, f.app r = x

variable [Fact p.Prime] [ZeroCast k p] [BM (Space k)]

lemma SingleAway.descent (h : SingleAway p f i)
    (pf : BProper f) (pi' : BProper i) (mi : Mono i) : DescentPair f i := by
  refine ⟨pf, pi', mi, fun z => ?_, fun z => ?_⟩
  · obtain ⟨K, _, _, _, _, x, rfl⟩ := pointPerfect p z
    by_cases hx : x ∈ Set.range i.app
    · obtain ⟨w, rfl⟩ := hx
      exact .inr ⟨_, ptMap_point ..⟩
    · obtain ⟨w, e⟩ := (h K x hx).exists
      subst x
      exact .inl ⟨_, ptMap_point ..⟩
  · obtain ⟨K, _, _, _, _, w, rfl⟩ := pointPerfect p z
    let a := (pb.fst f f).app w
    by_cases hx : f.app a ∈ Set.range i.app
    · right
      obtain ⟨r, e⟩ := hx
      exact ⟨point r ⊥, by rw [ptMap_point, ptMap_point, e]; rfl⟩
    · left
      refine ⟨point a ⊥, ?_⟩
      rw [ptMap_point]
      congr 1
      apply (pb.isPullback f f).app_ext
      · rw [← comp_app, pb.lift_fst]; rfl
      · rw [← comp_app, pb.lift_snd]
        exact (h K _ hx).unique rfl ((pb.isPullback f f).w_app w).symm

variable [ProperCancel (Space k)] [Biv (Space k)] [DescentAPI k] [HasPullbacks (Space k)]

/-- Defect, uniformly. Take ξ the negative restriction of the cutting-line
class; in our application this is the inner-stage hyperplane plus a term
from C, so the PB law for ξ follows by triangular shift. -/
lemma universal {q : E ⟶ C} {j : E ⟶ P} {μ : Op f} {J : Op j}
    (h : SingleAway p f i) (pf : BProper f) (pi' : BProper i) (mi : Mono i)
    (sq : IsPullback j q f i)
    (norm : μ.post f (Category.comp_id _) = 1) (ann : μ.thenAs J rfl = 0)
    (dj : J.HasDegree 1)
    {ξ : A E} (selfJ : A.pull j (J.post j (Category.comp_id _)) = -ξ)
    {Q : Op q} {m : ℕ} (pos : 0 < m) (strong : Q.Strong (1-m))
    (proj : Q.ProjLaw ξ m) : μ.UGap J := by
  have pj := pi'.base sq.flip
  have := sq.mono_fst_of_mono
  have mj : IsPullback (𝟙 _) (𝟙 _) j j := .of_vert_isIso_mono ⟨rfl⟩
  have d := h.descent pf pi' mi
  refine ugap_of_glue pf pj sq (DescentAPI.glue d sq) mj norm ann dj ?_ ?_ pos strong proj
  · have dξ := (dj.post (Category.comp_id _)).pull j
    rw [selfJ] at dξ
    exact (graded _ _).neg_mem_iff.mp dξ
  · rw [← selfJ, A.pull_apply, post_base _ pj (.id _) _ mj (Category.id_comp _) mj,
      post_id _ (.id _)]

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
