module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tints
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Through a lens at a point

If the Step uses a principal ultrafilter at i, arrows represent
without denominators, isomorphisms represent as isomorphisms at i,
and subobjects transport to *unique* subobjects at i.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart
open Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {U : UFrame I} {H : I → Heart}
variable {i : I}

omit [Serre.Available] in
private lemma pure_limit (h : U.f = pure i) {x : I → ℝ} {r : ℝ}
    (hr : Tendsto x U.f (𝓝 r)) : x i = r :=
  tendsto_nhds_unique (by rw [h]; simp [Tendsto]) hr

private lemma reflects_iso (h : U.f = pure i) {X Y : (plan U H).cat}
    {f : ∀ j, Mor (X.rep j) (Y.rep j)}
    (hf : ((plan U H).map X Y f).IsIso) : (f i).IsIso := by
  have t := U.ranked_transfers (fun j => (H j).C)
  have rk := pure_limit h (t.rk X Y f)
  apply Mor.Monic.isIso
  · apply (len_faithful _).monic_of_rk
    rw [rk, pure_limit h (t X)]
    exact Length.rk_monic _ hf.monic
  · apply (len_faithful _).epic_of_rk
    rw [rk, pure_limit h (t Y)]
    exact Length.rk_epic _ hf.epic

private lemma point_onto (h : U.f = pure i) (X Y : (plan U H).cat) :
    Function.Surjective ((plan U H).map X Y) := by
  classical
  intro g
  obtain ⟨W,s,f,hs,e⟩ := (plan U H).roof g
  let m : ∀ j, Mor (X.rep j) (Y.rep j) :=
    Function.update (fun _ => 0) i ((reflects_iso h hs).iso.inv ≫ₐ f i)
  refine ⟨m, hs.cancel_left.mp ?_⟩
  rw [e, ← ULPlan.map_seq]
  apply ULPlan.map_congr_ae
  rw [h, eventually_pure]
  rw [show m i = (reflects_iso h hs).iso.inv ≫ₐ f i from Function.update_self ..,
    ← Mor.seq_assoc]
  exact ((congrArg (· ≫ₐ f i) (reflects_iso h hs).iso.hom_inv).trans (Mor.aid_seq _))

namespace Clasp

variable {C : Ac.{0}} {E : AF C (step U H).C}
  {X Y : C} {R S : ∀ i, (H i).C} {x : Clasp E X R} {y : Clasp E Y S}

theorem exists_rel_iso (x : Clasp E X R) (y : Clasp E Y S)
    (h : U.f = pure i) {f : Mor X Y} (hf : f.IsIso) :
    ∃ g, x.Rel y f g ∧ (g i).IsIso := by
  obtain ⟨g,hg⟩ := point_onto h x.obj y.obj (x.lift y f)
  refine ⟨g, hg, reflects_iso (X := x.obj) (Y := y.obj) h ?_⟩
  rw [hg]
  exact x.iso.inv_isIso.seq ((E.map_isIso hf).seq y.iso.hom_isIso)

variable [Abel C]

theorem exists_tints (x : Clasp E X R) (s : Sb X) : ∃ t, x.Tints s t := by
  obtain ⟨t,ht⟩ := (plan U H).sub_surjective x.obj (x.iso.hom.push (E.sub s))
  exact ⟨t, ht.symm⟩

theorem Tints.pull {f : Mor X Y} {g : ∀ i, Mor (R i) (S i)} {s t}
    (hs : y.Tints s t) (hf : x.Rel y f g) (he : E.Exact) :
    x.Tints (f.pull s) (fun i => (g i).pull (t i)) := by
  rw [Tints, he.sub_pull, (plan U H).sub_pull x.obj y.obj g t]
  change _ = (x.map y g).pull ((plan U H).sub y.obj t)
  rw [← hs, hf, lift, Mor.seq_pull, Mor.seq_pull, y.iso.hom_monic.pull_push, x.iso.push_eq_pull]

variable {s s' : Sb X} {t t' : ∀ i, Sb (R i)}

theorem Tints.inf (hs : x.Tints s t) (hs' : x.Tints s' t') (he : E.Exact) :
    x.Tints (s ⊓ s') (fun i => t i ⊓ t' i) := by
  rw [Tints, he.sub_inf, x.iso.hom_monic.push_inf, hs, hs', ULPlan.sub_inf]

theorem Tints.unique (hs : x.Tints s t) (hs' : x.Tints s t') (h : U.f = pure i) :
    t i = t' i := by
  have d := pure_limit h ((U.ranked_transfers _).sbDist x.obj t t')
  rw [← hs, ← hs', ← Sb.dist_eq, ← Sb.dist_eq, dist_self] at d
  exact dist_eq_zero.mp d

theorem Tints.sb [Measured C] (hs : x.Tints s t)
    (he : E.Scales 1) (h : U.f = pure i) :
    (len _).sb (t i) = (len C).sb s := by
  rw [pure_limit h ((U.ranked_transfers _).sb x.obj t), ← hs,
    Length.sb_push_monic _ x.iso.hom_monic]
  exact (he.sb_mul _).trans (one_mul _)

theorem Tints.gap [Measured C] (hs : x.Tints s t) (hs' : x.Tints s' t')
    (he : E.Scales 1) (h : U.f = pure i) :
    gap (t i) (t' i) = gap s s' :=
  congrArg₂ (· - ·) (hs.sb he h) ((hs.inf hs' he.exact).sb he h)

end Clasp

end OAI.NumberTheory.Langlands.LatticeModifications.Heart
