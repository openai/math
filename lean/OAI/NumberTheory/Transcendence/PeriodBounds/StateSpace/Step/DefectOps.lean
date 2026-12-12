module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Defect
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradeBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SliceLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.DefectFinite
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.DefectExtra
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Rebase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.ProductStates

/-!
# Operations on pad defects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Change

open scoped ENNReal

lemma pair {α : Type} {l : Filter α} [l.NeBot] {f g : α → ℝ≥0∞} {x y z : ℝ≥0∞}
    (hx : x ≤ liminf f l) (hy : y ≤ liminf g l) (h : ∀ i, f i + g i ≤ z) :
    x + y ≤ z := by
  refine (add_le_add hx hy).trans ?_
  let u := Ultrafilter.of l
  have t (p : α → ℝ≥0∞) : Tendsto p u (𝓝 (u.map p).lim) := (u.map p).le_nhds_lim
  have b (p : α → ℝ≥0∞) : liminf p l ≤ (u.map p).lim :=
    (liminf_le_liminf_of_le (Ultrafilter.of_le l)).trans_eq (t p).liminf_eq
  exact (add_le_add (b f) (b g)).trans (le_of_tendsto' ((t f).add (t g)) h)

open Debt
variable [Arena.Facts] [DefectLaw]

section
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

section
variable [TensorFacts]

lemma Ds_tensor {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t ι) (x' y' : StateSpace A t κ) :
    (x.tensor x').Ds s (y.tensor y') = x.Ds s y + x'.Ds s y' := by
  refine tendsto_nhds_unique (tendsto_D_rho hs _ _)
    (((tendsto_D_rho hs x y).add (tendsto_D_rho hs x' y')).congr fun n => ?_)
  change ef s _ _ + ef s _ _ = ef s _ _
  rw [rho_tensor, rho_tensor]
  exact ((rewire s (radial (ι := ι ⊕ κ) n).divide.symm _ _).trans (Debt.pack s _ _ _ _)).symm

lemma Ds_reindex {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t ι) (e : ι ≃ κ) :
    (x.reindex e).Ds s (y.reindex e) = x.Ds s y := by
  refine tendsto_nhds_unique (tendsto_D_rho hs _ _) ((tendsto_D_rho hs x y).congr fun n => ?_)
  change ef s _ _ = ef s _ _
  rw [rho_reindex, rho_reindex]
  exact (rewire s ((radial n).relabel e) _ _).symm

end

open AmbientSpace (embed gradeQ_embed gradeK_embed)
variable [CoreFacts] [AmbientSpace.GradeBaseFacts] [GradeFacts] [DefectExtra]

lemma Ds_grade {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t (ι ⊕ κ)) :
    x.gradeQ.Ds s y.gradeQ + x.gradeK.Ds s y.gradeK ≤ x.Ds s y := by
  let e (n : ℕ) := (radial (ι := ι ⊕ κ) n).divide.toEquiv
  have g n : GoodChart (e n) := GoodChart.of_addEquiv _
  have c (z : StateSpace A t (ι ⊕ κ)) n : Arena.Caps t.l t.u (z.rho n) := caps_restrict ..
  have hQ (z : StateSpace A t (ι ⊕ κ)) :
      Tendsto (fun n => embed t (Arena.gradeQ (e n) (z.rho n))) atTop (𝓝 z.gradeQ.val) := by
    rw [val_gradeQ]
    exact ((AmbientSpace.lipschitz_gradeQ.continuous.tendsto _).comp (tendsto_rho z)).congr
      fun n => gradeQ_embed (radial n) _
  have cQ (z : StateSpace A t (ι ⊕ κ)) :
      ∀ᶠ n in atTop, Arena.Caps t.l t.u (Arena.gradeQ (e n) (z.rho n)) :=
    .of_forall fun n => (c _ _).gradeQ (g n)
  have hK (z : StateSpace A t (ι ⊕ κ)) :
      Tendsto (fun n => embed t (Arena.gradeK (e n) (z.rho n))) atTop (𝓝 z.gradeK.val) := by
    rw [val_gradeK]
    exact ((AmbientSpace.lipschitz_gradeK.continuous.tendsto _).comp (tendsto_rho z)).congr
      fun n => gradeK_embed (radial n) _
  have cK (z : StateSpace A t (ι ⊕ κ)) :
      ∀ᶠ n in atTop, Arena.Caps t.l t.u (Arena.gradeK (e n) (z.rho n)) :=
    .of_forall fun n => (c _ _).gradeK (g n)
  exact pair (Ds_le_liminf hs tendsto_radial (hQ x) (hQ y) (cQ x) (cQ y))
    (Ds_le_liminf hs tendsto_radial (hK x) (hK y) (cK x) (cK y))
    (fun n => (grade hs (g n) (c x n) (c y n)).trans (D_restrict_le ..))

end

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

section
variable [PileLaw]

lemma Ds_pile {s : ℝ} (hs : 0 ≤ s) {κ : Type} [Fintype κ]
      (x y : κ → StateSpace A t ι) :
    (pile x).Ds s (pile y) = ∑ i, (x i).Ds s (y i) := by
  refine tendsto_nhds_unique (tendsto_D_rho hs _ _)
    ((tendsto_finsetSum _ fun i _ => tendsto_D_rho hs (x i) (y i)).congr fun n => ?_)
  change _ = ef s _ _
  rw [rho_pile, rho_pile]
  unfold DigitBand.pile
  erw [rewire]
  erw [ef, f, A.shift_packPi, Arena.D_packPi,
    ENNReal.ofReal_sum_of_nonneg (by intros; exact Arena.defect_nonneg ..)]
  rfl

end

section
variable [RebaseLaw]

lemma Ds_rebase {s : ℝ} (hs : 0 ≤ s) {t' : Therm} (h : t.width = t'.width)
      (x y : StateSpace A t ι) :
    (x.rebase t').Ds s (y.rebase t') = x.Ds s y := by
  refine tendsto_nhds_unique (tendsto_D_restrict hs _ _)
    ((tendsto_D_restrict hs x y).congr fun B => ?_)
  rw [restrict_rebase h, restrict_rebase h]
  exact (Debt.shift ..).symm

end

omit [DefectLaw] [A.FlagInterpolation] [A.Fold] in
lemma through {X : Type} [AddCommGroup X] {s : ℝ} (hs : 0 ≤ s) {x y z w : A X}
    (hx : Arena.Caps t.l t.u x) (hy : Arena.Caps t.l t.u y)
    (hz : Arena.Caps t.l t.u z) (hw : Arena.Caps t.l t.u w) :
    ef s (Arena.lowOut x z) (Arena.lowOut y w) +
      ef s (Arena.highOut x z) (Arena.highOut y w) ≤
      ef s x y + ef s z w := by
  rw [← Debt.pack s x]
  exact grade hs GoodChart.diff (hx.pack hz) (hy.pack hw)

variable [CoreLaw] [DefectExtra]

section
variable [ComparatorLaw]

lemma Ds_out {s : ℝ} (hs : 0 ≤ s) (x x' y y' : StateSpace A t ι) :
    (x.lowOut x').Ds s (y.lowOut y') + (x.highOut x').Ds s (y.highOut y') ≤
      x.Ds s y + x'.Ds s y' := by
  have cl (u v : StateSpace A t ι) B :
      Arena.Caps t.l t.u (Arena.lowOut (u.restrict B) (v.restrict B)) := by
    simpa only [min_self] using (caps_restrict B u).lowOut (caps_restrict B v)
  have ch (u v : StateSpace A t ι) B :
      Arena.Caps t.l t.u (Arena.highOut (u.restrict B) (v.restrict B)) := by
    simpa only [max_self] using (caps_restrict B u).highOut (caps_restrict B v)
  exact pair
    (Ds_le_liminf hs tendsto_id (tendsto_lowOut x x') (tendsto_lowOut y y')
      (.of_forall (cl x x')) (.of_forall (cl y y')))
    (Ds_le_liminf hs tendsto_id (tendsto_highOut x x') (tendsto_highOut y y')
      (.of_forall (ch x x')) (.of_forall (ch y y')))
    (fun _ => (through hs (caps_restrict ..) (caps_restrict ..)
      (caps_restrict ..) (caps_restrict ..)).trans
      (add_le_add (D_restrict_le ..) (D_restrict_le ..)))

end

variable [SliceLaw]

lemma Ds_slice {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t ι) (r : t.Span) :
    (x.sliceLow r).Ds s (y.sliceLow r) + (x.sliceHigh r).Ds s (y.sliceHigh r) ≤ x.Ds s y := by
  have c p (u : StateSpace A t ι) B := SliceAux.capped r p (caps_restrict B u)
  refine pair
    (Ds_le_liminf hs tendsto_id (tendsto_sliceLow r x) (tendsto_sliceLow r y)
      (.of_forall (c .low x)) (.of_forall (c .low y)))
    (Ds_le_liminf hs tendsto_id (tendsto_sliceHigh r x) (tendsto_sliceHigh r y)
      (.of_forall (c .high x)) (.of_forall (c .high y)))
    (fun B => ?_)
  have a := A.caps_anchor (X := Labels B) r.prop.1 r.prop.2
  refine (through hs (caps_restrict B x) (caps_restrict B y) a a).trans ?_
  have v : ef s (A.anchor (Labels B) r) (A.anchor (Labels B) r) = 0 := by
    rw [ef,f,A.shift_anchor,Arena.D_anchor,max_eq_right (by linarith),mul_zero,ENNReal.ofReal_zero]
  rw [v,add_zero]
  exact D_restrict_le ..

end Change

theorem DefectOpLaw.of_prerequisites [Arena.Facts] [DefectLaw] [TensorFacts]
    [CoreFacts] [AmbientSpace.GradeBaseFacts] [GradeFacts] [DefectExtra] : DefectOpLaw where
  Ds_tensor := Change.Ds_tensor
  Ds_reindex := Change.Ds_reindex
  Ds_grade := Change.Ds_grade

theorem DefectCutLaw.of_prerequisites [Arena.Facts] [DefectLaw] [CoreLaw] [DefectExtra]
    [SliceLaw] [RebaseLaw] [ComparatorLaw] : DefectCutLaw where
  Ds_out := Change.Ds_out
  Ds_slice := Change.Ds_slice
  Ds_rebase := Change.Ds_rebase

theorem DefectPileLaw.of_prerequisites [Arena.Facts] [DefectLaw] [PileLaw] : DefectPileLaw where
  Ds_pile := Change.Ds_pile

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
