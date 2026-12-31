module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Lodge
public import OAI.NumberTheory.Langlands.UFrame.RankedFamily
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RectApprox
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Annual Taxes preserve StepBank
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Tax

open Pair
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  [Tensor E] [Abel E] [Measured E]
section
variable [TensorMeasured S] [TensorMeasured E] [Serre.Available.{0}]

abbrev yearly (t : Tax S E) (U : UFrame I) :
    Tax (U.ranked fun _ => S).cat (U.ranked fun _ => E).cat where
  toTFun := U.rankedFamilyT (fun _ => t.toTFun) (fun _ => t.scale)
  scale := U.rankedFamily_scales ..

lemma yearly_liftCut (t : Tax S E) (U : UFrame I)
    (X Y : (U.ranked fun _ => S).cat) (w : ∀ i, Sb (X.rep i ⊗ₒ Y.rep i)) :
    (t.yearly U).liftCut ((U.ranked _).sub (X ⊗ₒ Y) w) =
      (U.ranked _).sub (t.yearly U X ⊗ₒ t.yearly U Y) (fun i => t.liftCut (w i)) := by
  unfold liftCut yearly
  dsimp only
  rw [U.rankedFamily_sub, U.rankedFamily_mul, ← ULPlan.sub_pull]
  rfl

end

variable (t : Tax S E) {a b : S}

section
variable [TensorMeasured E]

private lemma pad_left (A : S) (W : Sb (a ⊗ₒ b)) :
    padL (t A) (t.liftCut W) =
      ((t.mul A a).hom ⊗ₐ aid (t b)).pull (t.liftCut (padL A W)) := by
  have h := (t.left A).pull_sub W
  rw [t.scale.exact.rightExact.seq_sub, t.scale.exact.seq_sub] at h
  unfold padL liftCut
  rw [left_pull, ← h, t.scale.exact.sub_pull]
  simp only [← Mor.seq_pull]
  rw [t.assoc]
  rfl

private lemma pad_right (B : S) (W : Sb (a ⊗ₒ b)) :
    padR (t B) (t.liftCut W) =
      (aid (t a) ⊗ₐ (t.mul b B).hom).pull (t.liftCut (padR B W)) := by
  let right : AI (t.toAF.seq (tRight (t B))) ((tRight B).seq t.toAF) :=
    ⟨fun a => t.mul a B, fun f => t.mul_nat_right f B⟩
  have h := right.pull_sub W
  rw [t.scale.exact.rightExact.seq_sub, t.scale.exact.seq_sub] at h
  apply (tAssoc _ _ _).hom_epic.pull_injective
  unfold padR liftCut
  rw [(tAssoc ..).hom_monic.pull_push,right_pull,← h]
  simp only [← Mor.seq_pull]
  rw [← t.assoc, Mor.seq_pull, Mor.seq_pull, Mor.seq_pull, ← t.scale.exact.sub_pull,
    (tAssoc ..).hom_monic.pull_push]
end

theorem rect_tail {W : Sb (a ⊗ₒ b)} (h : Rect W) : Rect (t.liftCut W) := by
  have k := t.scale.exact
  unfold liftCut
  induction h with
  | top =>
    rw [AF.sub_top, Mor.pull_top]
    exact .top
  | bot =>
    rw [AF.sub_bot, Mor.pull_bot, IsoA.hom_monic _ |>.ker]
    exact .bot
  | sup _ _ x y =>
    rw [k.sub_sup, IsoA.hom_epic _ |>.pull_sup]
    exact .sup x y
  | inf _ _ x y =>
    rw [k.sub_inf, Mor.pull_inf]
    exact .inf x y
  | pull _ _ _ x =>
    rw [k.sub_pull, ← Mor.seq_pull, ← t.mul_nat, Mor.seq_pull]
    exact .pull _ _ x
  | @push a b c d f g W _ x =>
    have hh := Rect.push (t.map f) (t.map g) x
    convert hh using 1
    apply (t.mul c d).hom_monic.push_injective
    rw [(t.mul _ _).hom_epic.push_pull, k.sub_push, ← Mor.seq_push, t.mul_nat,
      Mor.seq_push, (t.mul _ _).hom_epic.push_pull]

private lemma near_tail {W : Sb (a ⊗ₒ b)} {d} (h : RectNear W d) :
    RectNear (t.liftCut W) d := by
  obtain ⟨V,r,le⟩ := h
  refine ⟨_,t.rect_tail r, ?_⟩
  rw [liftCut, liftCut, dist_pull_iso, t.scale.sbDist_mul, one_mul]
  exact le

variable [TensorMeasured E]

theorem approx_tail {W : Sb (a ⊗ₒ b)} {e} (h : RectApprox W e) :
    RectApprox (t.liftCut W) e := by
  intro d hd
  obtain ⟨A,B,u,v,p⟩ := h.atPair d hd
  refine ⟨t A,t B,(t.scale.len_eq _).trans u, (t.scale.len_eq _).trans v,?_⟩
  rw [t.pad_left, padR_pull, t.pad_right]
  exact ((t.near_tail p).pull _ _).pull _ _

variable [TensorMeasured S] [Serre.Available.{0}]

theorem step_credit {U : UFrame I} {X Y : (U.ranked fun _ => S).cat}
    {W : Sb (X ⊗ₒ Y)} {e} (h : stepBank U _ W e) :
    stepBank U _ ((t.yearly U).liftCut W) e := by
  obtain ⟨w,rfl⟩ := (U.ranked _).sub_surjective _ W
  rw [yearly_liftCut]
  exact stepBank.of_rep _ fun d hd => (h w rfl d hd).mono fun _ => t.approx_tail

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Tax
