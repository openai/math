module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.Metric
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermMap
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
import OAI.NumberTheory.Langlands.ReversalNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts

/-!
# Core families for sample laws in both orientations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Base.Dual

open ArithmeticIntersections Arith Filter
open scoped Topology

private theorem germ_ext {B : Base} {γ η : ReturnGerm B.P} (h : γ.filter = η.filter) :
    γ = η := by
  unfold ReturnGerm.filter at h
  have t : γ.time = η.time :=
    tendsto_nhds_unique γ.tendsto_time (by rw [h]; exact η.tendsto_time)
  have u : γ.ultra = η.ultra := Ultrafilter.coe_injective h
  cases γ
  cases η
  cases u
  cases t
  rfl

variable {B E : Base} {r : Reversal B.R E.R} (d : B.Dual E r)

/-- Index transport; preserves horizon and prime. -/
def ix (i : PIndex B.P) : PIndex E.P :=
  (i.1, ⟨i.2.1, (d.prime i.2.1).eval i.2.2⟩)

variable [EvalSimplex]

theorem germ_exists (γ : ReturnGerm B.P) :
    ∃ η : ReturnGerm E.P, η.filter = γ.filter.map d.ix :=
  γ.map_eval E.P (fun p => (d.prime p).eval)
    (.of_forall fun _ => (d.prime _).measurePreserving_eval)

private theorem ix_ix (i : PIndex B.P) : d.symm.ix (d.ix i) = i :=
  congrArg (fun e => ((i.1, ⟨i.2.1, e⟩) : PIndex B.P)) ((d.prime _).symm_eval_eval _)

private theorem germ_germ (γ : ReturnGerm B.P) :
    (d.symm.germ_exists (d.germ_exists γ).choose).choose = γ := by
  apply germ_ext
  rw [(d.symm.germ_exists _).choose_spec, (d.germ_exists γ).choose_spec, map_map]
  simp [Function.comp_def, d.ix_ix]

/-- Return germs correspond by transport in evaluation. -/
def germEquiv : ReturnGerm B.P ≃ ReturnGerm E.P where
  toFun γ := (d.germ_exists γ).choose
  invFun γ := (d.symm.germ_exists γ).choose
  left_inv := by exact d.germ_germ
  right_inv := by exact d.symm.germ_germ

theorem filter_germEquiv (γ : ReturnGerm B.P) :
    (d.germEquiv γ).filter = γ.filter.map d.ix :=
  (d.germ_exists γ).choose_spec

theorem time_germEquiv (γ : ReturnGerm B.P) :
    (d.germEquiv γ).time = γ.time := by
  apply tendsto_nhds_unique (d.germEquiv γ).tendsto_time
  change Tendsto pTime (d.germEquiv γ).filter _
  rw [d.filter_germEquiv, tendsto_map'_iff]
  exact γ.tendsto_time

theorem lim_germEquiv (γ : ReturnGerm B.P)
    {Z : Type*} [TopologicalSpace Z] [Nonempty Z] (f : PIndex E.P → Z) :
    (d.germEquiv γ).lim f = γ.lim (fun i => f (d.ix i)) := by
  rw [ReturnGerm.lim, d.filter_germEquiv, limUnder, map_map]
  rfl

variable [TangentAPI] [HaveCanSpec] [B.Valid] [E.Valid]

theorem directed_germEquiv (γ : ReturnGerm B.P) (A : B.R.Bundle)
    (b : ℝ) (X Y : ℝ → A.Cut) :
    (d.germEquiv γ).directed (r.bundle A) b (fun t => r.cut (X t)) (fun t => r.cut (Y t)) =
    γ.directed A b Y X := by
  unfold ReturnGerm.directed
  rw [d.lim_germEquiv]
  congr 1
  funext i
  let p := i.2.1
  exact congrArg (· / deltaPrime p)
    (((d.prime p).matches_eval i.2.2).gap_sp_cut
      (B.prime p).canSpec (E.prime p).canSpec A (depthLo p b) 0 (X i.1) (Y i.1))

theorem distance_germEquiv (γ : ReturnGerm B.P) (A : B.R.Bundle)
    (b : ℝ) (X Y : ℝ → A.Cut) :
    (d.germEquiv γ).distance (r.bundle A) b (fun t => r.cut (X t)) (fun t => r.cut (Y t)) =
    γ.distance A b X Y := by
  simp only [ReturnGerm.distance, d.directed_germEquiv, add_comm]

end OAI.NumberTheory.Langlands.Base.Dual

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

variable {R S : Arith} (r : Reversal R S) {A : R.Bundle}

theorem cheap_cut (hn : A.Neutral) (X : ℝ → A.Cut) :
    (r.bundle A).Cheap (fun t => r.cut (X t)) ↔ A.Cheap X := by
  have hs : Function.Surjective (fun p : A.Cut => (r.cut p : (r.bundle A).Cut)) :=
    r.cut_surjective
  refine forall_congr' fun ε => forall_congr' fun _ =>
    Filter.eventually_congr (.of_forall fun n => ?_)
  refine hs.exists.trans (exists_congr fun p => ?_)
  rw [d_cut, hn.deg, EReal.coe_zero, sub_zero]
  exact (and_congr (iff_of_eq (congrArg (· ≤ ε)
    (r.isometry_cut.dist_eq (X n) p))) Iff.rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections Arith

variable {B E : Base} {r : Reversal B.R E.R}

namespace Base.Dual
variable (d : B.Dual E r) {G : Type}

/-- Selection and velocities are transported on matched prime evaluations. -/
structure Corresponds (s : Sample B.P G) (t : Sample E.P G) : Prop where
  vel p e f : (d.prime p).Matches e f → s.h p e = t.h p f
  sel p e f : (d.prime p).Matches e f → (e ∈ s.sel p ↔ f ∈ t.sel p)

namespace Corresponds

variable [EvalSimplex] {d} {s : Sample B.P G} {t : Sample E.P G}
  (c : d.Corresponds s t)

include c

theorem selected (γ : ReturnGerm B.P) :
    (d.germEquiv γ).Selected t ↔ γ.Selected s := by
  unfold ReturnGerm.Selected
  rw [d.filter_germEquiv, Filter.eventually_map]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i =>
    (c.sel _ _ _ ((d.prime _).matches_eval _)).symm)

section
variable [Nonempty G] [TopologicalSpace G]

theorem theta (γ : ReturnGerm B.P) :
    (d.germEquiv γ).theta t = γ.theta s := by
  unfold ReturnGerm.theta
  rw [d.time_germEquiv, d.lim_germEquiv]
  have hh : (fun i => t.h (d.ix i).2.1 (d.ix i).2.2) =
      (fun i => s.h i.2.1 i.2.2) := funext fun i => (c.vel _ _ _ ((d.prime _).matches_eval _)).symm
  rw [hh]

end

variable [Group G] [TopologicalSpace G] [TangentAPI] [HaveCanSpec] [B.Valid] [E.Valid]
  (A : B.R.Bundle) (F : TimeGroup G → A.Cut)

theorem matching :
    t.Matching (r.bundle A) (fun z => r.cut (F z)) ↔ s.Matching A F := by
  simp only [Sample.Matching, d.germEquiv.surjective.forall, c.selected, c.theta,
    d.distance_germEquiv]

theorem isCoreFamily :
    t.IsCoreFamily (r.bundle A) (fun z => r.cut (F z)) ↔ s.IsCoreFamily A F := by
  have ic : Continuous (fun z => r.cut (F z)) ↔ Continuous F :=
    r.isometry_cut.isEmbedding.continuous_iff.symm
  constructor
  · intro hf
    have hn := r.neutral_bundle.mp hf.neutral
    exact ⟨hn, fun _ => Bundle.visible_of_dense _ _, ic.mp hf.continuous,
      fun z => (r.cheap_cut hn _).mp (hf.cheap z), (c.matching A F).mp hf.matching⟩
  · intro hf
    have hn := hf.neutral
    exact ⟨r.neutral hn, fun _ => Bundle.visible_of_dense _ _, ic.mpr hf.continuous,
      fun z => (r.cheap_cut hn _).mpr (hf.cheap z), (c.matching A F).mpr hf.matching⟩

theorem core (p : A.Cut) :
    t.Core (r.bundle A) (r.cut p) ↔ s.Core A p := by
  have hs : Function.Surjective (fun (H : TimeGroup G → A.Cut) z => r.cut (H z)) := by
    intro H
    choose K h using fun z => r.cut_surjective (H z)
    exact ⟨K, funext h⟩
  unfold Sample.Core
  exact hs.exists.trans (exists_congr fun H =>
    and_congr (c.isCoreFamily A H) r.cut_injective.eq_iff)

end Corresponds
end Base.Dual
end OAI.NumberTheory.Langlands
