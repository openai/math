module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthConservation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.StopParameters
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Conjugation

/-!
# §G length remark; stops (*Arithmetic estimates*)

Parameter choice, order and length checks. For other readings on
the Activation, see CuspComparison (e.g. we read Good here through Corral).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
open Filter Topology LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open scoped Compass Kinetic

variable [Digit] [Compass]
variable {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}

section

variable {K : LogScale B.U} {a : Activation B} {g : Bond} (h : a.Diamond K t g)
include h

lemma corral_plus : Corral g K.height (a.plus t) :=
  Eventually.of_forall fun i => ⟨h.plus i, h.plus_glows.close i⟩

lemma corral_minus : Corral g K.height (a.minus t) :=
  Eventually.of_forall fun i => ⟨h.minus i, h.minus_glows.close i⟩

lemma length_remark (ht : 0 < t.width) :
    let x := a.minus t
    let y := a.plus t
    x.Good ∧ y.Good ∧
    x.obj ≠ y.obj ∧ x.obj.length = y.obj.length ∧
      ∀ᶠ i in B.U, x i ≠ y i ∧ (x i).length = (y i).length := by
  intro x y
  have hp := (corral_plus h).good
  have hn := (corral_minus h).good
  have hd : ¬ x.obj ≤ y.obj := by
    rw [FullBand.le_iff, h.D']
    exact (map_ne_zero_iff _ (RingHom.injective _)).mpr ht.ne'
  have ne : x.obj ≠ y.obj := fun e => hd e.le
  refine ⟨hn, hp, ne, sub_left_inj.mp (h.minus_edge.length.trans h.plus_edge.length.symm), ?_⟩
  apply Eventually.and
  · exact Ultrafilter.eventually_not.mpr fun e =>
      ne (hn.shows.eq_of_eventuallyEq hp.shows e)
  · filter_upwards [hp.localized] with i hi
    -- Like FullBand.length_conj
    change (StateSpace.act (conjMatrix Unit) (a.plus t i)).length = _
    rw [StateSpace.length_act hi, Real.norm_eq_abs, abs_det_conjMatrix, Real.log_one, mul_zero, sub_zero]
    · exact abs_ne_zero.mp ((abs_det_conjMatrix Unit).symm ▸ one_ne_zero)

end

namespace Oven

variable (o : Oven B)

omit [Compass] [B.VanishingBatch] in
lemma high : ∀ᶠ i in B.U, 1 ≤ o.k i :=
  o.K.grows.eventually (eventually_ge_atTop _)

lemma wick_budget :
    ∃ b : Bond, ∀ {α : Type} {B : Batch α} [B.VanishingBatch] (o : Oven B),
      Corral b o.k (wick B) := by
  obtain ⟨b, hb⟩ := lantern_close .unit
  exact ⟨b, fun o => o.high.mono fun _ hi => ⟨lantern_maxwell, amplify hb hi⟩⟩

lemma wick_good : (wick B).Good := by
  obtain ⟨_, hb⟩ := lantern_close .unit
  exact ⟨Eventually.of_forall (fun _ => tame hb), Eventually.of_forall (fun _ => lantern_maxwell)⟩

def pole (C : ℝ) : Stick B := fun i => stop _ (o.k i) C

lemma pole_budget (C : ℝ) :
    ∃ b : Bond, ∀ {α : Type} {B : Batch α} [B.VanishingBatch] (o : Oven B),
      Corral b o.k (o.pole C) := by
  obtain ⟨b, hb⟩ := stop_close C
  exact ⟨b, fun o => o.high.mono fun _ hi => ⟨stop_maxwell, hb hi⟩⟩

lemma pole_good (C : ℝ) : (o.pole C).Good := by
  obtain ⟨_, hb⟩ := pole_budget C
  exact (hb o).good

lemma lower_good : o.lower.Good := o.pole_good _
lemma upper_good : o.upper.Good := o.pole_good _

variable {x : Stick B}

lemma pinch_good (hx : x.Good) : (o.pinch x).Good :=
  (hx.highOut o.lower_good).lowOut o.upper_good

lemma pinch_obj (hx : x.Good) :
    (o.pinch x).obj = (x.obj ⊔ o.lower.obj) ⊓ o.upper.obj :=
  ((hx.shows.highOut o.lower_good.shows).lowOut o.upper_good.shows).eq

lemma repeatable : o.Repeatable where
  wick_good := wick_good
  lower_good := o.lower_good
  upper_good := o.upper_good
  pinch_good := o.pinch_good
  monotone hx hy h := by
    rw [o.pinch_obj hx, o.pinch_obj hy]
    exact inf_le_inf (sup_le_sup h le_rfl) le_rfl
  idem hx := by
    rw [o.pinch_obj (o.pinch_good hx), o.pinch_obj hx]
    exact le_antisymm
      (inf_le_inf (sup_le inf_le_left le_sup_right) le_rfl)
      (le_inf le_sup_left inf_le_right)
  fixed hx hb := by
    rw [o.pinch_obj hx, sup_eq_left.mpr hb.1, inf_eq_left.mpr hb.2]

/-- Choosing stops takes only one bond: at a parameter symmetric
about zero averaging interval, then separating by dial shift. -/
lemma brackets {g : Bond} (hp : Corral g o.k (o.pole (-(1/2)))) (hx : Corral g o.k x)
    (hc : girth g ≤ o.C) :
    o.Brackets x := by
  let u i := (o.C - -(1/2)) * o.k i
  have hu : ∀ᶠ i in B.U, girth g * o.k i ≤ u i :=
    o.high.mono fun _ h =>
      mul_le_mul_of_nonneg_right (by linarith only [hc]) (zero_le_one.trans h)
  have sep := hp.separate hx o.high hu
  have lo : (o.pole _).dial u = o.lower :=
    funext fun _ => roll_dial _ (-(1/2)) _ _
  have v : -u = (fun i => (mirror o.C - -(1/2)) * o.k i) := by
    ext; simp only [Pi.neg_apply, u, mirror]; ring
  have up : (o.pole (-(1/2))).dial (-u) = o.upper := by
    rw [v]
    exact funext fun _ => roll_dial ..
  rw [lo, up] at sep
  exact sep

lemma individual {g : Bond} (hp : Corral g o.k (wick B)) (hx : Corral g o.k x)
    (hc : girth g ≤ o.C) :
    o.Individual x := by
  intro u hu
  refine ⟨hp.good.dial u, hp.good.dial (-u), hp.separate hx o.high ?_⟩
  filter_upwards [o.high, hu] with i hi hui
  exact (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hi)).trans hui.1

lemma threshold (b : Bond) :
    ∀ᶠ C in atTop, ∀ {d : Therm → Bond} (_ : d Therm.unit = b)
      {α : Type} (B : Batch α) [B.VanishingBatch]
      (K : LogScale B.U),
      ∀ a : Activation B, a.TracedActivation K d → (Oven.mk K C).Ready a := by
  obtain ⟨w, hw⟩ := wick_budget
  obtain ⟨p, hp⟩ := pole_budget (-(1/2))
  obtain ⟨wp, lw, lp⟩ := exists_ge_ge w p
  obtain ⟨g, bb, lg⟩ := exists_ge_ge b wp
  have bw := lw.trans lg
  have bp := lp.trans lg
  refine (eventually_ge_atTop (girth g)).mono ?_
  intro C hC d e α B _ K a ha
  let o : Oven B := ⟨K, C⟩
  have bd : d .unit ≤ g := e.le.trans bb
  have hd := ha.diamond .unit (by simp)
  have W := (hw o).weaken bw
  have P := (hp o).weaken bp
  have R := (corral_plus hd).weaken bd
  have L := (corral_minus hd).weaken bd
  exact ⟨⟨o.brackets P W hC, o.brackets P L hC, o.brackets P R hC⟩,
    o.individual W W hC, o.individual W L hC, o.individual W R hC⟩

end Oven

omit [Digit] [Compass] in
theorem lengthBounds_holds : Compass → ShuttersClaim := by
  intro _
  exact
    { length := fun _ _ _ _ ha _ ht => length_remark (ha.diamond _ ht) ht
      repeatable := fun _ _ o _ => o.repeatable
      threshold := Oven.threshold }

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
