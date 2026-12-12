module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterUnits
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PermutationIdentities

/-!
# Old readings

Solution side, toward the D2 recipe and OldUnits. Adapting
OAI.NumberTheory.Transcendence.Schanuel.D.Ancient.Design to our two-stage stabilization,
and to arbitrary common-starting temperatures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel
open scoped Alphabet NNReal

-- Quadratic criterion. Cf. OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.W, private bus_eq;
-- same statement and similar proof.
private lemma bus_of_quadratic {Z : Type*} [MetricSpace Z] (r : Ray Z)
    (x : Z) (a b : ℝ)
    (h : ∀ t : ℝ≥0, dist x (r t) ^ 2 = a + 2*t*b + (t*r.speed)^2) :
    r.bus x = b := by
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.map_coe_atTop.le
  apply tendsto_nhds_unique (r.tendsto_sq x)
  simpa only [zero_add] using
    (((tendsto_const_nhds (x := a/2)).div_atTop ht).add_const b).congr'
      (show (fun t : ℝ≥0 => a/2/t + b) =ᶠ[atTop]
        fun t => (dist x (r t)^2 - (t*r.speed)^2) / (2*t) from by
          filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t (ht' : 0 < (t : ℝ))
          rw [h]
          field_simp
          ring)

section Reading

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [NegligiblePermutation]
variable {X Y Z W : Type} [Alphabet X]

lemma datum_exists (f : X → Y) {l t : ℝ} (h : l ≤ t) :
    ∃ p : F.room (F.old X), ∀ n, F.Paint n (fun j => F.meter n f (F.bottom j) l t) p :=
  paint_through_sq rfl _ _
    ((F.bottom_le l).mono fun j hj => F.dist_meter_flask_sq 0 f hj h (F.bottom_nonpos j))
    (fun n => (F.bottom_le l).mono fun _ hj => F.next_meter n f hj h)

def datum (f : X → Y) (l t : ℝ) : F.room (F.old X) :=
  (F.datum_exists f (le_max_left l t)).choose

variable {l t : ℝ}

lemma paint_datum (f : X → Y) (h : l ≤ t) (n : ℕ) :
    F.Paint n (fun j => F.meter n f (F.bottom j) l t) (F.datum f l t) :=
  ((F.datum_exists f (le_max_left l t)).choose_spec n).congr
    (.of_forall fun _ => by rw [max_eq_right h])

lemma datum_law {f : X → Y} {g : X → Z} (h : Refines f g)
    {l' t' : ℝ} (ht : l ≤ t) (ht' : l' ≤ t') :
    dist (F.datum f l t) (F.datum g l' t') ^ 2 =
      (t - t') ^ 2 * shannon g + (t - l') ^ 2 * (shannon f - shannon g) +
        (l - l') ^ 2 * (width X - shannon f) := by
  refine (F.paint_datum f ht 0).dist_sq (F.paint_datum g ht' 0) ?_
  filter_upwards [F.bottom_le l, F.bottom_le l'] with _ a b
  exact F.dist_meter_sq 0 h a ht b ht'

lemma datum_diag (f : X → Y) (t : ℝ) :
    F.datum f t t = F.beam X t :=
  (F.paint_datum f le_rfl 0).eq (F.paint_beam X 0 t)
    ((F.bottom_le t).mono fun _ h => F.meter_diag 0 f h)

variable (X) in
lemma datum_id (h : l ≤ t) :
    F.datum (@id X) l t = F.beam X t :=
  (F.paint_datum _ h 0).eq (F.paint_beam X 0 t)
    ((F.bottom_le l).mono fun _ hl => F.meter_id 0 X hl h)

lemma datum_pair [Alphabet Z] (f : X → Y) (g : Z → W) (h : l ≤ t) :
    F.datum (Prod.map f g) l t =
      run (F.oldZip X Z) (F.datum f l t ⊠ F.datum g l t) :=
  (F.paint_datum _ h 0).eq
    (((F.paint_datum f h 0).pack (F.paint_datum g h 0)).act
      (g := F.oldZip X Z) strict_ok le_rfl)
    ((F.bottom_le l).mono fun _ hl => F.meter_pair 0 f g hl h)

lemma map_datum [Alphabet Y] (e : X ≃ Y) (f : X → Z) (h : l ≤ t) :
    run (F.oldMap e) (F.datum f l t) = F.datum (f ∘ e.symm) l t :=
  ((F.paint_datum f h 0).act (g := F.oldMap e) strict_ok le_rfl).eq
    (F.paint_datum _ h 0) ((F.bottom_le l).mono fun _ hl => F.map_meter 0 e f hl h)

lemma dist_datum_beam_sq (f : X → Y) (h : l ≤ t) (s : ℝ) :
    dist (F.datum f l t) (F.beamLine X s) ^ 2 =
      (t - s)^2 * shannon f + (l - s)^2 * (width X - shannon f) := by
  rw [show F.beamLine X s = _ from (F.datum_diag f s).symm, F.datum_law (.refl f) h le_rfl]
  ring

lemma bus_datum (f : X → Y) (h : l ≤ t) :
    (F.beamLine X).pos.bus (F.datum f l t) =
      -(t * shannon f + l * (width X - shannon f)) := by
  refine bus_of_quadratic _ _ (t^2 * shannon f + l^2 * (width X - shannon f)) _ (fun s => ?_)
  rw [Line.pos_apply, F.dist_datum_beam_sq f h, Line.pos_speed, mul_pow,
    show (F.beamLine X).speed ^ 2 = _ from Real.sq_sqrt (width_nonneg X)]
  ring

lemma parallel_datum (f : X → Y) (h : l ≤ t) :
    F.datum f l t ∈ (F.beamLine X).parallel := by
  rw [Line.parallel, Set.mem_ofPred_eq, F.bus_datum f h, neg_add_eq_zero]
  symm
  refine bus_of_quadratic _ _ (t^2 * shannon f + l^2 * (width X - shannon f)) _ (fun s => ?_)
  rw [Line.neg_apply, F.dist_datum_beam_sq f h, Line.neg_speed, mul_pow,
    show (F.beamLine X).speed ^ 2 = _ from Real.sq_sqrt (width_nonneg X)]
  ring

lemma datum_shifted (f : X → Y) (h : l ≤ t) :
    (F.beamLine X).shift l (F.datum f 0 (t-l)) = F.datum f l t := by
  have h0 := sub_nonneg.mpr h
  rw [← dist_eq_zero, ← sq_eq_zero_iff,
    Line.dist_shift_sq _ (F.parallel_datum f h0) (F.parallel_datum f h),
    F.datum_law (.refl f) h0 h, F.bus_datum f h, F.bus_datum f h0, mul_pow,
    show (F.beamLine X).speed ^ 2 = _ from Real.sq_sqrt (width_nonneg X)]
  ring

end Reading

theorem oldUnits_holds : OldUnits where
  paint := by
    intro _ _ _ F _ _ _ _ _ r n X Y _ f l t h
    have rd := (r.paint_read_of_nonneg n f (sub_nonneg.mpr h)).unique
      (F.paint_datum f (sub_nonneg.mpr h) n)
    rw [r.embed_shift, rd, F.datum_shifted f h]
    exact F.paint_datum f h n

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
