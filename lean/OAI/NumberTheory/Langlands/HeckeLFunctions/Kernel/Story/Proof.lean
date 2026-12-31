module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Story.Statement
import OAI.NumberTheory.Langlands.Cue
import OAI.NumberTheory.Langlands.Harmonic.KernelUnary

/-!
# Projective kernel theorem

Paper 3 §26
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Story

open Schatten

section

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

private lemma elementary_in (d u v) :
    H.scalarChart.includeK (elementary H d u v) =
      H.scalarChart.cross (H.gradeIn d.rev u) (H.gradeIn d v) := by
  rw [Chart.includeK_eq, Finset.sum_eq_single d]
  · rw [elementary, Pi.single_eq_same, Chart.part_tmul]
  · intro e _ he
    rw [elementary, Pi.single_eq_of_ne he, map_zero]
  · simp

private def pairing (d : Fin 3) : H.grade d.rev ≃L[ℂ] StrongDual ℂ (H.grade d) :=
  .ofBijective (H.scalarChart.pairing d)
    (LinearMap.ker_eq_bot_of_injective (H.scalar_compatible.perfect d).1)
    (LinearMap.range_eq_top.mpr (H.scalar_compatible.perfect d).2)

private lemma orient {y} (hy : H.unary.gr.Homog 2 y) :
    y = H.gradeIn 2 (H.q.top y) :=
  (H.gradeIn_out 2 y |>.trans hy.proj_self).symm

private lemma cup (d : Fin 3) (x u) :
    H.gradeIn d x * H.gradeIn d.rev u = H.gradeIn 2 (pairing H d u x) := by
  have h := H.unary.homog_mul (H.homog_gradeIn d x) (H.homog_gradeIn d.rev u)
  rw [show (d.val : ℤ) + d.rev.val = 2 by rw [Fin.val_rev]; omega] at h
  exact orient H h

private lemma op_rank (d u v x) :
    H.scalarChart.op (H.scalarChart.includeK (elementary H d u v)) d x =
      pairing H d u x • v := by
  rw [elementary_in]
  dsimp only [Chart.op, ContinuousLinearMap.comp_apply]
  rw [H.scalar_compatible.action, map_smul]
  exact congrArg _ (H.gradeOut_in d v)

private lemma op_other (d u v e) (h : e ≠ d) :
    H.scalarChart.op (H.scalarChart.includeK (elementary H d u v)) e = 0 := by
  ext x
  rw [elementary_in]
  dsimp only [Chart.op, ContinuousLinearMap.comp_apply]
  rw [H.scalar_compatible.action, map_smul]
  erw [H.scalar_compatible.right.disjoint (Ne.symm h) v, smul_zero]
  rfl

private lemma supertrace (t : Product H) :
    H.pullR dd (H.scalarChart.includeK t) =
      H.gradeIn 2 (∑ d : Fin 3, (-1 : ℂ)^d.val *
        trace (H.scalarChart.op (H.scalarChart.includeK t) d)) := by
  have hw := H.scalar_compatible.valid_includeK t
  rw [← H.scalar_diagonal.diag hw]
  exact orient H ((H.pullR dd).homog ((H.scalar_valid _).mp hw))

private def coordinates : Product H ≃L[ℂ] (H.R 2).gr.piece 2 :=
  .equivOfInverse
    (H.scalarChart.includeK.codRestrict _ fun t =>
      (H.scalar_valid _).mp (H.scalar_compatible.valid_includeK t))
    (H.scalarChart.coords.comp (Submodule.subtypeL _))
    H.scalar_diagonal.coords_include
    (fun w => Subtype.ext ((H.scalar_valid w).mpr w.2))

end

open FundamentalCurve Forms CompactlySupported Permission

variable {k : Type} [Field k] [Points k] {G : Ground} {H : Harmonic G.K}
    {A : Album k G H} {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {degree : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}
    (p : A.Plays d₀ degree)
    (r : ∀ P, Harmonic.Recital (p.prepared P))
    (N : Harmonic.Cutoff)

include r in
private lemma identifies (P : Permission G.Z) (d : ℤ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : V ≃L[ℂ] (H.R P.n).gr.piece d) :
    Identifies A N P d (fun v => p.play P N (e v)) := by
  have u := (r P).realizes N
  constructor
  · exact u.injective.comp (Subtype.val_injective.comp e.injective)
  · intro x
    rw [u.top d x]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨e.symm ⟨y,hy⟩, by rw [e.apply_symm_apply]; exact hyx⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, (e v).property, rfl⟩
  · refine ⟨e.symm ∘ (H.toR N P.n).grade d,
      e.symm.toHomeomorph.isQuotientMap.comp (u.quotient_grade d), fun x => ?_⟩
    rw [Function.comp_apply, e.apply_symm_apply]
    exact u.rep x

private def curve (d : Fin 3) : H.grade d →ₗ[ℂ] Coh A N (single G.Z) :=
  (p.play _ N).toLinearMap.comp (H.gradeIn d).toLinearMap

private def box (U hU) : Product H →ₗ[ℂ] Coh A N (pair U hU) :=
  (p.play _ N).toLinearMap.comp H.scalarChart.includeK.toLinearMap

private lemma curve_apply (d x) : curve p N d x = p.play _ N (H.gradeIn d x) := rfl
private lemma box_apply (U hU t) :
    box p N U hU t = p.play _ N (H.scalarChart.includeK t) := rfl

open Harmonic
variable [G.DivPull] [HaveOmega k]
include r

/-- The graph headline in geometric coordinates. -/
public theorem headline : Headline A degree := by
  have := p.nt
  obtain ⟨op, hop⟩ := H.scalar_diagonal.equivalence
  refine ⟨inferInstance, inferInstance, fun P => (p.prepared P).good, fun N =>
    ⟨curve p N, box p N, pairing H, op, H.graphAverage, ?_⟩⟩
  refine {
    curve_top := fun d =>
      identifies p r N (single _) d.val (H.ofGrade d).toContinuousLinearEquiv
    curve_unit := ?_
    curve_form := ?_
    orientation := ?_
    motion := ?_
    box_top := fun U hU => identifies p r N (Permission.pair U hU) 2 (coordinates H)
    external := ?_
    change := ?_
    cup := ?_
    rankOne := ?_
    other := ?_
    supertrace := ?_
    integrable := fun b d => (H.grade d).integrable_timeAverage b.continuous b.hasCompactSupport
    integral := fun b d => (H.grade d).timeAverage_apply b.continuous b.hasCompactSupport
    criterion := fun U hU b => (r _).projective_graph N b
    action := ?_
  }
  · change p.play (single G.Z) N (H.gradeIn 0 (1 : ℂ)) = 1
    rw [H.gradeIn_zero, one_smul, map_one]
  · intro x
    refine Eq.trans ?_ (((r _).realizes N).rep _)
    rw [H.toR_form]
    rfl
  · intro f
    refine ((r (single _)).unary N _ f).trans ?_
    exact congrArg (p.play (single _) N) (H.smul_ornt _)
  · intro d z x
    exact (p.move_play N (translate z) (H.gradeIn d x)).trans
      (congrArg _ ((H.pullR_shift z _).trans (H.unaryPull_gradeIn d z x)))
  · intro U hU d u v
    rw [curve_apply, curve_apply, p.move_play, p.move_play, ← map_mul, box_apply]
    exact congrArg _ ((elementary_in H d u v).trans (H.scalar_cross _ _))
  · intro U hU t
    rw [box_apply, box_apply, p.move_play]
    refine congrArg _ ?_
    exact DFunLike.congr_fun (H.pullR_id 2) _
  · intro d x u
    rw [curve_apply, curve_apply, curve_apply, ← map_mul]
    exact congrArg _ (cup H d x u)
  · intro d u v x
    rw [← hop]
    exact op_rank H d u v x
  · intro d u v e h
    rw [← hop]
    exact op_other H d u v e h
  · intro t
    simp_rw [← hop]
    rw [box_apply, curve_apply, p.move_play]
    exact congrArg _ (supertrace H t)
  · intro U hU b t h d
    have ht : H.KernelGraph b (H.scalarChart.includeK t) :=
      (H.kernel_graph_iff degree hU b _).mp (((r _).kernel N ..).mpr h)
    exact (hop _ _).symm.trans (ht.operator d)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Story
