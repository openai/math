module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradeBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorMany
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreLength
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle

/-!
# Grading and split test

After OAI.NumberTheory.Transcendence.Schanuel.Pad.Pop; uses Circuit saturation lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Grading

variable [Arena.Facts] [AmbientSpace.GradeBaseFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

open AmbientSpace (embed)

lemma price_q {B : DigitBand (ι ⊕ κ)} (x : AmbientSpace A t (ι ⊕ κ))
    (y : A (Labels B)) :
    dist x.gradeQ (embed t (B.q y)) ≤ dist x (embed t y) := by
  rw [DigitBand.q, ← AmbientSpace.gradeQ_embed]
  exact AmbientSpace.lipschitz_gradeQ.dist_le_mul _ _ |>.trans (by simp)

lemma preserve_q {x : AmbientSpace A t (ι ⊕ κ)} {a S} (h : x.Close a S) :
    x.gradeQ.Close a S := by
  intro n hn
  obtain ⟨y,c,d⟩ := h n hn
  exact ⟨(radial n).q y, c.gradeQ (GoodChart.of_addEquiv _), (price_q ..).trans d⟩

lemma price_k {B : DigitBand (ι ⊕ κ)} (x : AmbientSpace A t (ι ⊕ κ))
    (y : A (Labels B)) :
    dist x.gradeK (embed t (B.k y)) ≤ dist x (embed t y) := by
  rw [DigitBand.k, ← AmbientSpace.gradeK_embed]
  exact AmbientSpace.lipschitz_gradeK.dist_le_mul _ _ |>.trans (by simp)

lemma preserve_k {x : AmbientSpace A t (ι ⊕ κ)} {a S} (h : x.Close a S) :
    x.gradeK.Close a S := by
  intro n hn
  obtain ⟨y,c,d⟩ := h n hn
  exact ⟨(radial n).k y, c.gradeK (GoodChart.of_addEquiv _), (price_k ..).trans d⟩

variable [CoreFacts]

lemma val_gradeQ (x : StateSpace A t (ι ⊕ κ)) : x.gradeQ.val = x.val.gradeQ := by
  exact val_map (AmbientSpace.lipschitz_gradeQ.continuous.comp isometry_val.continuous)
    (fun _ ⟨a,h⟩ => ⟨a,preserve_q h⟩) x

lemma close_gradeQ {a : Bond} {S : ℝ} {x : StateSpace A t (ι ⊕ κ)} (h : x.Close a S) :
    x.gradeQ.Close a S := by
  rw [Close, val_gradeQ]; exact preserve_q h

lemma localized_gradeQ {x : StateSpace A t (ι ⊕ κ)} (h : x.Localized) :
    x.gradeQ.Localized := by
  exact h.imp fun _ => close_gradeQ

lemma tendsto_q {x : StateSpace A t (ι ⊕ κ)} (h : x.Localized) :
    Tendsto (fun n => (radial n).len t ((radial n).q (x.rho n))) atTop (𝓝 x.gradeQ.length) := by
  obtain ⟨a,g⟩ := h
  refine tendsto_length_of_approx (localized_gradeQ g.localized) (a+a) ?_
  filter_upwards [a.ready_eventually 1] with n hn
  rw [val_gradeQ]
  exact (price_q _ (x.rho n)).trans ((close_dist g hn le_rfl).trans (by
    rw [two_mul]; exact Bond.fee_add ..))

lemma val_gradeK (x : StateSpace A t (ι ⊕ κ)) : x.gradeK.val = x.val.gradeK := by
  exact val_map (AmbientSpace.lipschitz_gradeK.continuous.comp isometry_val.continuous)
    (fun _ ⟨a,h⟩ => ⟨a,preserve_k h⟩) x

lemma close_gradeK {a : Bond} {S : ℝ} {x : StateSpace A t (ι ⊕ κ)} (h : x.Close a S) :
    x.gradeK.Close a S := by
  rw [Close, val_gradeK]; exact preserve_k h

lemma localized_gradeK {x : StateSpace A t (ι ⊕ κ)} (h : x.Localized) :
    x.gradeK.Localized := by
  exact h.imp fun _ => close_gradeK

lemma tendsto_k {x : StateSpace A t (ι ⊕ κ)} (h : x.Localized) :
    Tendsto (fun n => (radial n).len t ((radial n).k (x.rho n))) atTop (𝓝 x.gradeK.length) := by
  obtain ⟨a,g⟩ := h
  refine tendsto_length_of_approx (localized_gradeK g.localized) (a+a) ?_
  filter_upwards [a.ready_eventually 1] with n hn
  rw [val_gradeK]
  exact (price_k _ (x.rho n)).trans ((close_dist g hn le_rfl).trans (by
    rw [two_mul]; exact Bond.fee_add ..))

lemma length_grade {x : StateSpace A t (ι ⊕ κ)} (h : x.Localized) :
    x.gradeQ.length + x.gradeK.length = x.length := by
  exact tendsto_nhds_unique ((tendsto_q h).add (tendsto_k h))
    ((tendsto_length h).congr fun n => ((radial n).len_pair t (x.rho n)).symm)

lemma sq_grade (x y : StateSpace A t (ι ⊕ κ)) :
    dist x.gradeQ y.gradeQ ^ 2 + dist x.gradeK y.gradeK ^ 2 ≤ dist x y ^ 2 := by
  rw [← dist_val, ← dist_val x.gradeK, val_gradeQ, val_gradeQ, val_gradeK, val_gradeK]
  exact AmbientSpace.sq_grade x.val y.val

section Test

open BundleLabels

omit [AmbientSpace.GradeBaseFacts] [A.FlagInterpolation] [CoreFacts] in
lemma split_test (n : ℕ) (x : A (box (ι ⊕ κ) n))
    (h : run ((radial n).relabel (swapRight ι κ)).toEquiv
      ((radial n).pile (fun _ => x)) = (radial n).pile (fun _ => x)) :
    x = (radial n).stitch ((radial n).q x) ((radial n).k x) := by
  let R : DigitBand (ι ⊕ κ) := radial n
  let d : box (ι ⊕ κ) n ⇝ (box ι n ◇ box κ n) := R.divide.toEquiv
  let U := box ι n × box κ n
  let y := run d x
  have hc : run crossG (y ⊠ y) = y ⊠ y := by
    let f : U × U → box (Bool × (ι ⊕ κ)) n :=
      fun p i => R.divide.symm (if i.1 then p.1 else p.2) i.2
    have g := congrArg (BundleLabels.label f) h
    erw [label_run, DigitBand.label_pile, DigitBand.label_pile,
      Fintype.prod_bool, Fintype.prod_bool] at g
    apply label_injective
    dsimp only [y]
    rw [label_run, label_pack, label_pack]
    simp only [label_run]
    refine Eq.trans ?_ g
    exact congrArg₂ (· * ·)
      (congrArg (BundleLabels.label · x) (by funext p i; cases i <;> rfl))
      (congrArg (BundleLabels.label · x) (by funext p i; cases i <;> rfl))
  obtain ⟨a,b,g⟩ := Saturated.split_of_cross y hc
  have w : R.stitch a b = x :=
    (congrArg (run (invG d)) g.symm).trans (run_inv ..)
  change x = R.stitch (R.q x) (R.k x)
  erw [← w, DigitBand.q_stitch, DigitBand.k_stitch]

end Test

open AmbientSpace.Tensor
variable [TensorFacts]

lemma gradeQ_tensor (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).gradeQ = x := by
  apply ext
  rw [val_gradeQ, val_tensor]
  have a := AmbientSpace.holds_rep x.val
  exact (holds_tensor a (AmbientSpace.holds_rep y.val)).gradeQ.unique
    (a.congr (.of_forall fun n => ((radial n).q_stitch _ _).symm))

lemma gradeK_tensor (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).gradeK = y := by
  apply ext
  rw [val_gradeK, val_tensor]
  have b := AmbientSpace.holds_rep y.val
  exact (holds_tensor (AmbientSpace.holds_rep x.val) b).gradeK.unique
    (b.congr (.of_forall fun n => ((radial n).k_stitch _ _).symm))

variable [AmbientSpace.AmbientFacts]

lemma split_swap {x : StateSpace A t (ι ⊕ κ)}
      (h : (x.power Bool).reindex (swapRight ι κ) = x.power Bool) :
    x = x.gradeQ.tensor x.gradeK := by
  apply ext
  rw [val_tensor, val_gradeQ, val_gradeK]
  have a := AmbientSpace.holds_rho (lives x)
  refine (a.congr ?_).unique (holds_tensor a.gradeQ a.gradeK)
  refine .of_forall fun n => split_test n (x.rho n) ?_
  have g := congrArg (rho n) h
  rw [rho_reindex, power, rho_pile] at g
  exact g

end Grading

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
