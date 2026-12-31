module

public import OAI.NumberTheory.Langlands.LMS.ArithMix
import OAI.NumberTheory.Langlands.EN.AugCost
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Old firm cone

Protection under extensions; reduce (as for tensors) to projection
monotonicity for full local tilts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ArithSetup

open Langlands

open Langlands.EN Set

variable {C C' : Ac} [Tensor C] [Rows C] [Tensor C'] [Rows C'] {V : Type}
  (D : ArithSetup C V) (D' : ArithSetup C' V) {A : Row C} {B : Row C'}
  (ι : ∀ p, D.system p A → D'.system p B)

structure Protects : Prop where
  isometry (p) : Isometry (ι p)
  weight : D'.wt = D.wt
  cost {S : RefSpec V} (z : D.Refs S A) (x : D.G A) :
    D'.cost S (fun i => ι _ (z i)) (ι .gen x) = D.cost S z x
  projects (x : D'.G B) : IsGeoProj (range (ι .gen)) x (geoProj (range (ι .gen)) x)
  improves {S : RefSpec V} (hs : S.Valid D.wt) (z : D.Refs S A) (x : D'.G B) :
    D'.cost S (fun i => ι _ (z i)) (geoProj (range (ι .gen)) x) ≤
      D'.cost S (fun i => ι _ (z i)) x
  minimizer {S : RefSpec V} (hs : S.Valid D.wt) (z : D.Refs S A) :
    D'.minimizer S (fun i => ι _ (z i)) = ι .gen (D.minimizer S z)

private theorem pair {X Y : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
    [MetricSpace Y] [Zero Y] [CAT0Cone Y] {f : X → Y}
    (h : Isometry f) (hf : f 0 = 0)
    {x p y : Y} (hp : IsGeoProj (range f) x p) (hy : y ∈ range f) :
    pairing x y ≤ pairing p y := by
  have H (z : Y) (hz : z ∈ range f) :
      pairing x z ≤ pairing x p - dist p 0 ^ 2 + pairing p z := by
    unfold pairing
    linear_combination hp.obtuse z hz / 2
  have h2 := H (dilate 2 p) (by
    obtain ⟨u,hu⟩ := hp.mem
    rw [← hu]
    exact ⟨_, dilate_of_dist_sq f 1 hf (fun _ _ => by rw [h.dist_eq, one_mul]) u 2⟩)
  rw [pairing_dilate_right _ _ zero_le_two, pairing_dilate_right _ _ zero_le_two,
    pairing_self] at h2
  linear_combination H y hy + h2

theorem protects
    (hd : D.Good) (hd' : D'.Good)
    (ha : D.Neutral A) (hb : D'.Neutral B)
    (hw : D'.wt = D.wt)
    (hi : ∀ p, Isometry (ι p)) (hz : ι .gen 0 = 0)
    (hw0 : ∀ v, 0 < D.wt v)
    (hm : ∀ s (z : ∀ v, D.L v A) (x : D.G A),
      D'.base s (fun v => ι (.loc v) (z v)) (ι .gen x) = D.base s z x)
    (hp : ∀ s (z : ∀ v, D.L v A) (x y : D'.G B), IsGeoProj (range (ι .gen)) x y →
      D'.base s (fun v => ι (.loc v) (z v)) y ≤
        D'.base s (fun v => ι (.loc v) (z v)) x) :
    D.Protects D' ι := by
  have := hd.cone
  have := hd'.cone
  have pr (x : D'.G B) :=
    (hi .gen).geoConvex_range.isGeoProj (hi .gen).isUniformInducing.isComplete_range (range_nonempty _) x
  let lift {S : RefSpec V} (z : D.Refs S A) : D'.Refs S B := fun i => ι _ (z i)
  have hc {S : RefSpec V} (z : D.Refs S A) x :
      D'.cost S (lift z) (ι .gen x) = D.cost S z x := by
    classical
    have hh : D'.height (ι .gen x) = D.height x := by
      simpa [base, baseCost] using hm ∅ (fun _ => 0) x
    simp only [cost, augCost, hh]
    generalize he : D.height x = t
    cases t with
    | bot => simp
    | top => simp
    | coe c =>
      have hJ p (w : D.system p A) :
          (D'.sunMap B p).J (ι .gen x) (ι p w) = (D.sunMap A p).J x w := by
        cases p with
        | gen =>
          rw [D.J_gen_eq, D'.J_gen_eq]
          unfold pairing
          rw [← hz]
          simp only [(hi .gen).dist_eq]
        | loc v =>
          have e := hm {v} (Function.update (fun _ => 0) v w) x
          simp only [base, baseCost, hh, he, hw, Finset.sum_singleton, Function.update_self,
            ← EReal.coe_sub, EReal.coe_eq_coe_iff, sub_right_inj] at e
          exact mul_left_cancel₀ (hw0 v).ne' e
      simp only [lossSum, lift, hJ]
  have imp {S : RefSpec V} (hs : S.Valid D.wt) (z : D.Refs S A) (x : D'.G B) :
      D'.cost S (lift z) (geoProj (range (ι .gen)) x) ≤ D'.cost S (lift z) x := by
    have hs' : S.Valid D'.wt := hw.symm ▸ hs
    refine augCost_le_augCost (R := D'.sunMap B) (height := D'.height) hs' (lift z) _ _
      (fun p a => a ∈ range (ι p))
      (fun _ => range_nonempty _) (fun i => mem_range_self (z i)) ?_ ?_
    · intro a ha
      rw [D'.J_gen_eq, D'.J_gen_eq]
      exact pair (hi .gen) hz (pr x) ha
    · intro s w hw'
      choose v hv using hw'
      rw [← funext hv]
      exact hp s v _ _ (pr x)
  refine ⟨hi, hw, hc, pr, imp, ?_⟩
  intro S hs z
  have a : IsHN (D.cost S z) (D.minimizer S z) := (hd.goodHeight ha).isHN_aug hs z
  have b : IsHN (D'.cost S (lift z)) (D'.minimizer S (lift z)) :=
    (hd'.goodHeight hb).isHN_aug (hw.symm ▸ hs) (lift z)
  symm
  apply b.unique
  let x := D'.minimizer S (lift z)
  obtain ⟨u,hu⟩ := (pr x).mem
  have ho y : D'.obj S (lift z) (ι .gen y) = D.obj S z y := by
    unfold ArithSetup.obj EN.obj
    rw [hc, ← hz, (hi _).dist_eq]
  change D'.obj S (lift z) _ ≤ D'.obj S (lift z) x
  rw [ho]
  refine le_trans (show D.obj S z _ ≤ D.obj S z u from a.min _) ?_
  rw [← ho, hu]
  refine add_le_add (imp hs z x) (EReal.coe_le_coe_iff.mpr ?_)
  have hd₀ := (pr x).dist_le (isGeoProj_self ⟨0, hz⟩)
  gcongr

end OAI.NumberTheory.Langlands.LMS.ArithSetup
