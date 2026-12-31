module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cable
public import OAI.NumberTheory.Langlands.ULRel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Cables along a raw object
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Topology
open Filter (Tendsto Eventually)


open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith}
variable [Serre.Available.{0}] {X Y : Raw U R}

structure Rope (X : Raw U R) where
  cable (i : I) : Cable (X.rep i)

namespace Rope

variable (x : Rope X) (y : Rope Y)

abbrev B (i : I) := (x.cable i).B
abbrev tag (i : I) := (x.cable i).tag

def Stable : Prop :=
  Tendsto (fun i => (x.tag i).defect (len _)) U.f (𝓝 0)

structure Calm : Prop where
  stable : x.Stable
  ui : UI U x.B

@[instance_reducible]
def plus : Rope (bip X Y) := ⟨fun i => (x.cable i).plus (y.cable i)⟩

@[instance_reducible]
def tensor : Rope (X ⊗ₒ Y) := ⟨fun i => (x.cable i).tensor (y.cable i)⟩

@[instance_reducible]
def unit (U : UFrame I) (R : Arith) : Rope (tUnit (Raw U R)) :=
  ⟨fun _ => Cable.on R.unit⟩

abbrev Bounded := (rawPlan U R).ok (fun i => (x.B i).gen)

@[instance_reducible]
def obj (h : x.Bounded) : Raw U R :=
  (rawPlan U R).q ⟨_, h⟩

theorem stable_iff (h : x.Bounded) : x.Stable ↔ ∃ e : IsoA X (x.obj h),
    (rawPlan U R).rel X _ x.tag = e.hom.asRel := by
  simp_rw [eq_comm (b := Mor.asRel _), ← RelA.defect_zero_iff (len_faithful _)]
  have w := (U.ranked_transfers _).rel_defect X (x.obj h) x.tag
  unfold Stable
  exact ⟨tendsto_nhds_unique w, fun e => e ▸ w⟩

variable {x y}

theorem Stable.len_lim (h : x.Stable) :
    Tendsto (fun i => (x.B i).rank) U.f (𝓝 (len _ X)) := by
  have hx := U.ranked_transfers _ X
  have h0 : Tendsto (fun i => len _ (X.rep i) - (x.B i).rank) U.f (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [Real.dist_eq, sub_zero]; exact (x.tag i).variation_le_defect _) h)
  simpa only [sub_zero, sub_sub_cancel] using! hx.sub h0

theorem Stable.bd (h : x.Stable) : x.Bounded :=
  h.len_lim.isBoundedUnder_le

def Stable.iso (h : x.Stable) : IsoA X (x.obj h.bd) :=
  ((x.stable_iff h.bd).mp h).choose

theorem Stable.rel (h : x.Stable) :
    (rawPlan U R).rel X _ x.tag = h.iso.hom.asRel :=
  ((x.stable_iff h.bd).mp h).choose_spec

private theorem tag_plus (h : x.Stable) (k : y.Stable) :
    (rawPlan U R).rel (bip X Y) _ (x.plus y).tag =
      (bip.iso h.iso k.iso).hom.asRel := by
  refine ((rawPlan U R).rel_prod X (x.obj h.bd) Y (y.obj k.bd) x.tag y.tag).trans ?_
  rw [h.rel, k.rel, RelA.run_asRel_prod]; rfl

theorem Stable.plus (h : x.Stable) (k : y.Stable) : (x.plus y).Stable :=
  ((x.plus y).stable_iff ((rawPlan U R).repr (bip (x.obj h.bd) (y.obj k.bd))).2).mpr
    ⟨_, tag_plus h k⟩

theorem Stable.iso_plus (h : x.Stable) (k : y.Stable) :
    (h.plus k).iso = bip.iso h.iso k.iso :=
  RelA.iso_ext_rel ((h.plus k).rel.symm.trans (tag_plus h k))

private theorem tag_tensor (h : x.Stable) (k : y.Stable) :
    (rawPlan U R).rel (X ⊗ₒ Y) _ (x.tensor y).tag =
      (h.iso.tensor k.iso).hom.asRel := by
  refine ((rawPlan U R).rel_twist X (x.obj h.bd) Y (y.obj k.bd) x.tag y.tag).trans ?_
  rw [h.rel, k.rel, RelA.twist_asRel]; rfl

theorem Stable.tensor (h : x.Stable) (k : y.Stable) : (x.tensor y).Stable :=
  ((x.tensor y).stable_iff ((rawPlan U R).repr (x.obj h.bd ⊗ₒ (y.obj k.bd))).2).mpr
    ⟨_, tag_tensor h k⟩

theorem Stable.iso_tensor (h : x.Stable) (k : y.Stable) :
    (h.tensor k).iso = h.iso.tensor k.iso :=
  RelA.iso_ext_rel ((h.tensor k).rel.symm.trans (tag_tensor h k))

theorem Calm.plus (h : x.Calm) (k : y.Calm) (u : UIClosed U fun _ => R) : (x.plus y).Calm :=
  ⟨h.stable.plus k.stable, u.bip h.ui k.ui⟩

theorem Calm.tensor (h : x.Calm) (k : y.Calm) (u : UIClosed U fun _ => R) : (x.tensor y).Calm :=
  ⟨h.stable.tensor k.stable, u.tensor h.ui k.ui⟩

theorem calm_unit (u : UIClosed U fun _ => R) : (unit U R).Calm := by
  refine ⟨?_, u.unit⟩
  exact tendsto_const_nhds.congr fun i => (RelA.defect_refl _).symm

theorem iso_unit (h : (unit U R).Stable) : h.iso = IsoA.refl _ :=
  RelA.iso_ext_rel (h.rel.symm.trans (((rawPlan U R).rel_refl (tUnit _)).trans (by simp)))

def Agrees (x z : Rope X) : Prop := ∀ i, (x.cable i).Agrees (z.cable i)

theorem Agrees.symm {z : Rope X} (h : x.Agrees z) : z.Agrees x := fun i => (h i).symm

end Rope

open RelA

namespace Cable.Link

omit [Serre.Available]

variable {P : R.G} {a b : Cable P} {j : IsoA a.B.gen b.B.gen}

theorem lift (h : a.Link b j) : ∃ f : IsoA a.B.obj b.B.obj, a.B.map b.B f.hom = j.hom := by
  have k := h.form
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form] at k
  exact ⟨_, k.1.map_liftIso_hom k.2⟩

theorem rel (h : a.Link b j) : a.tag ≫ᵣ j.hom.asRel = b.tag := by
  rw [h.tag.eq]
  simp

theorem defect_le (h : a.Link b j) :
    b.tag.defect (len _) ≤ a.tag.defect (len _) := by
  rw [← h.rel]
  refine (defect_seq ..).trans ?_
  rw [defect_isIso _ j.hom_isIso, add_zero]

end Cable.Link

namespace Rope

variable {x z : Rope X}

theorem Calm.transfer [R.Coherent] (h : x.Calm) (k : x.Agrees z) : z.Calm := by
  choose j kj using k
  refine ⟨squeeze_zero (fun _ => defect_nonneg ..) (fun i => (kj i).defect_le)
    h.stable, h.ui.of_iso ?_⟩
  exact Eventually.of_forall fun i => ⟨(kj i).lift.choose⟩

theorem Stable.relate (h : x.Stable) (k : z.Stable)
    (j : ∀ i, IsoA (x.B i).gen (z.B i).gen)
    (hj : ∀ i, (x.cable i).Link (z.cable i) (j i)) :
    h.iso.hom ≫ₐ (rawPlan U R).map _ _ (fun i => (j i).hom) = k.iso.hom := by
  suffices ∀ {f g : Mor X (z.obj k.bd)}, f.asRel = g.asRel → f = g from this (by
    rw [seq_asRel, ← h.rel, ← k.rel, ← ULPlan.rel_asRel, ← ULPlan.rel_seq]
    exact congrArg _ (funext fun i => (hj i).rel))
  intro f g e
  refine Mor.ext fun x => ?_
  rw [← asRel_rel, e, asRel_rel]

abbrev Cuts (x : Rope X) := ∀ i, (x.B i).Cut

def cut (x : Rope X) (s : x.Cuts) : Sb X :=
  (rawPlan U R).sub X fun i => (x.tag i).pull (s i)

theorem cut_congr {s t : x.Cuts} (h : ∀ᶠ i in U.f, s i = t i) : x.cut s = x.cut t :=
  (rawPlan U R).sub_congr_ae X (h.mono fun _ e => congrArg _ e)

theorem cut_link {j : ∀ i, IsoA (x.B i).gen (z.B i).gen} (k : ∀ i, (x.cable i).Link (z.cable i) (j i)) (s : x.Cuts) :
    z.cut (fun i => (j i).hom.push (s i)) = x.cut s :=
  congrArg _ (funext fun i => by
    simpa using ((k i).tag.pull (s i)).symm)

namespace Stable

variable (h : x.Stable) (s t : x.Cuts)

theorem cut_eq :
    x.cut s = h.iso.sub.symm ((rawPlan U R).sub _ s) := by
  refine ((rawPlan U R).sub_rel_pull X (x.obj h.bd) x.tag s).trans ?_
  rw [h.rel, asRel_pull]; rfl

include h

theorem cut_tag (u : ∀ i, Sb (X.rep i)) :
    x.cut (fun i => (x.tag i).push (u i)) = (rawPlan U R).sub X u := by
  rw [h.cut_eq, (rawPlan U R).sub_rel_push X, h.rel, asRel_push]
  exact h.iso.sub.symm_apply_apply _

theorem cut_top : x.cut (fun _ => ⊤) = ⊤ := by rw [h.cut_eq, ULPlan.sub_top, map_top]

theorem cut_bot : x.cut (fun _ => ⊥) = ⊥ := by rw [h.cut_eq, ULPlan.sub_bot, map_bot]

theorem cut_sup : x.cut (fun i => s i ⊔ t i) = x.cut s ⊔ x.cut t := by
  rw [h.cut_eq, h.cut_eq, h.cut_eq, ULPlan.sub_sup, map_sup]

theorem cut_inf : x.cut (fun i => s i ⊓ t i) = x.cut s ⊓ x.cut t := by
  rw [h.cut_eq, h.cut_eq, h.cut_eq, ULPlan.sub_inf, map_inf]

theorem cut_mono {s t : x.Cuts} (k : ∀ᶠ i in U.f, s i ≤ t i) : x.cut s ≤ x.cut t := by
  rw [h.cut_eq, h.cut_eq]
  exact h.iso.sub.symm.monotone ((rawPlan U R).sub_mono_ae _ k)

theorem cut_rk :
    Tendsto (fun i => rk (s i)) U.f (𝓝 (rk (x.cut s))) := by
  have w := (U.ranked_transfers _).sb (x.obj h.bd) s
  rw [h.cut_eq]
  change Tendsto _ _ (𝓝 ((len _).sb (h.iso.hom.pull _)))
  rw [h.iso.pull_eq_push, Length.sb_push_monic _ h.iso.inv_monic]
  exact w

theorem cut_dist :
    Tendsto (fun i => dist (s i) (t i)) U.f (𝓝 (dist (x.cut s) (x.cut t))) := by
  simp only [RankMetric.dist_eq_rdist, rdist_eq]
  rw [← h.cut_sup, ← h.cut_inf]
  exact (h.cut_rk _).sub (h.cut_rk _)

end Stable
end Rope

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
