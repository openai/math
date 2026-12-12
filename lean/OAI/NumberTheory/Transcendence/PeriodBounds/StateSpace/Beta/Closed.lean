module

import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ProductProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.CostRules
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ClosedCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ProductsAndCollars
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.EnergyBounds

/-!
# Fee and cost rules on closed surfaces

Proof for `StateSpace.Beta.Tray`. Using Dew's unary and binary passage
from fee to cost, and D's split and grade lowering theorems.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceEnergy FieldRecovery SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped OAI.NumberTheory.Transcendence.Schanuel ENNReal

universe u v w

public theorem ScalePricing.of_prerequisites [Spring.{u,v}] [Arch.{u,v}] :
    ScalePricing.{u,v} where
  scale i hi _ hr hd S _ _ _ _ d := {
    hole hP f := by rw [Spring.scale hi hd hP f, mul_div_assoc]
    field hf := by
      refine ⟨hf.thenLocal (LipschitzWith.locallyLipschitz
        (K := ⟨_, hr.le⟩) (.of_dist_le_mul fun x y => (hd x y).le)), ?_⟩
      rw [Arch.similarity hf i _ hr hd hi, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]
  }

public theorem PairPricing.of_prerequisites [Shell.{u,v,w}] [Wrap.{u,v,w}] :
    PairPricing.{u,v,w} where
  pair i hi hd S _ _ _ _ d := {
    hole hP f g := by rw [Shell.fee_map₂ hP hi hd f g, add_div]
    field hf hg := by
      have h := (pair_lip hd).locallyLipschitz
      refine ⟨(hf.pairWith hg).thenLocal h, ?_⟩
      rw [Wrap.pair i h (fun hP => Shell.fee_map₂ hP hi hd) hf hg, ENNReal.add_div]
  }

namespace Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [Digit] {A : Arena} {X Q K : Type} [Facts]

public lemma short_split : LipschitzWith 1 (splitState : A (Q × K) → _) := by
  apply LipschitzWith.of_dist_le_mul
  simpa only [NNReal.coe_one, one_mul] using (dist_split (A := A) (Q := Q) (K := K))

public lemma short_splitQ : LipschitzWith 1 (splitQ : A (Q × K) → _) :=
  .of_dist_le_mul fun x y => (Split.left_le _ _ (splitK x) (splitK y)).trans
    (short_split.dist_le_mul x y)

public lemma short_splitK : LipschitzWith 1 (splitK : A (Q × K) → _) :=
  .of_dist_le_mul fun x y => (Split.right_le (splitQ x) (splitQ y) _ _).trans
    (short_split.dist_le_mul x y)

public lemma short_grades (e : X ≃ Q × K) :
    LipschitzWith 1 (fun x : A X => gradeQ e x ⊠ gradeK e x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, ← sq_le_sq₀ dist_nonneg dist_nonneg, sq_pack]
  exact dist_grade e x y

public lemma short_gradeQ (e : X ≃ Q × K) : LipschitzWith 1 (gradeQ e : A X → _) :=
  .of_dist_le_mul fun x y => by rw [NNReal.coe_one, one_mul]; exact dist_gradeQ e x y

public lemma short_gradeK (e : X ≃ Q × K) : LipschitzWith 1 (gradeK e : A X → _) :=
  .of_dist_le_mul fun x y => by rw [NNReal.coe_one, one_mul]; exact dist_gradeK e x y

namespace SurfaceCostProof

variable [Alphabet Q] [Alphabet K] [Alphabet X] [A.Spry]
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]

omit [Facts] in
lemma pack_bill [PairPricing.{1,1,1}] (d : ℕ) :
    Invoice.Pair S d (fun x : A Q => fun y : A K => x ⊠ y) :=
  PairPricing.pair _ PreservesInterpolation.wMap_pack sq_pack _ _

omit [Facts] in
public lemma drops [Bound.{1,1}] {p : A X → A Q} (hl : LocallyLipschitz p)
    (hm : ∀ {ι : Type} [Finite ι] {P : ι → Port S}, Legal P →
      ∀ a, fee P (p ∘ a) ≤ fee P a)
    (d : ℕ) : Invoice.Drop S d p where
  hole hP f := div_le_div_of_nonneg_right (hm hP f) (by positivity)
  field hf := ⟨hf.thenLocal hl, ENNReal.div_le_div_right (Bound.map p hl hm hf) _⟩

omit [Facts] [Alphabet X] in
lemma both [PairPricing.{1,1,1}] {p : A X → A Q} {q : A X → A K} {d : ℕ}
    (hp : LipschitzWith 1 p) (hq : LipschitzWith 1 q)
    (h : Invoice.Drop S d (fun x => p x ⊠ q x)) :
    Invoice.Drop S d (fun x => p x ⊠ q x) ∧ Invoice.Split S d p q := by
  have bill := pack_bill (A := A) (Q := Q) (K := K) (S := S) d
  exact ⟨h, {
    hole hP f := (bill.hole hP _ _).symm.le.trans (h.hole hP f)
    field hf :=
      let fp := hf.thenLocal hp.locallyLipschitz
      let fq := hf.thenLocal hq.locallyLipschitz
      ⟨fp, fq, (bill.field fp fq).2.symm.le.trans (h.field hf).2⟩
  }⟩

variable [Bound.{1,1}] [Charge.{1}] [Spring.{1,1}]

lemma grades (d : ℕ) (e : X ≃ Q × K) :
    Invoice.Drop S d (fun x : A X => gradeQ e x ⊠ gradeK e x) := by
  refine drops (short_grades e).locallyLipschitz (fun hP f => ?_) d
  simp_rw [← grade_pack]
  refine (grade_le_fee hP (run e ∘ f)).trans ?_
  have hw : WMap (run e : A X → A (Q × K)) := PreservesInterpolation.wMap_run _
  rw [Spring.scale hw (r := 1) (fun _ _ => by simp) hP]
  simp

lemma tray_result [PairPricing.{1,1,1}] (d : ℕ) : A.Tray S d where
  split _ _ :=
    both short_splitQ short_splitK
      (drops short_split.locallyLipschitz (fun hP f => split_le_fee hP f) d)
  grade e := both (short_gradeQ e) (short_gradeK e) (grades d e)

end SurfaceCostProof
end Arena

public theorem SurfaceCostRules.of_prerequisites [Arena.Facts] [Bound.{1,1}] [Charge.{1}]
    [PairPricing.{1,1,1}] [Spring.{1,1}] : SurfaceCostRules where
  tray _ _ _ _ _ _ _ d := Arena.SurfaceCostProof.tray_result d

end OAI.NumberTheory.Transcendence.PeriodBounds
