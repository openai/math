module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Singer
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.PolarCell
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Pole
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LMS.Cross

/-!
# Polar pins for a wind on auxiliary labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open Real _root_.Filter Topology

private lemma parallel {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X]
    {f : ℝ → X} (h : IsGeoLine f) {x : X}
    (d : ∀ t, dist x (f t) ^ 2 + dist x (f (-t)) ^ 2 =
      2 * (dist x (f 0) ^ 2 + t^2 * dist (f 1) (f 0) ^ 2)) :
    GeoParallel f x := by
  apply tendsto_nhds_unique (((titsEnd f).tendsto_Q (f 0) x).add ((titsBack f).tendsto_Q (f 0) x))
  refine (tendsto_const_nhds.div_atTop (a := dist x (f 0) ^ 2) tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [id,Tits.Q,h.end_ray _ ht.le,h.back_ray _ ht.le,h.end_speed,h.back_speed,
    zero_add,zero_sub]
  field_simp
  linarith only [d t]

open EN Lab Rack FB
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

namespace Singer

open Geometry.Langlands

attribute [local instance] BT.Flat.cat

variable (q : Singer R p C) (A N : Lab K) (c : ℝ)

def draft : RayBeam (State q.geo (A.prod N)) :=
  (stripe q.geo A c).tens (stripe q.geo N (-c))

def ballast : RayBeam (State q.geo (A.prod N)) :=
  (stripe q.geo A c).tens 0

section
omit [LMS.CompletionTheory]

private lemma anchor_sq (x y) : dist (anchor q.geo A x) (anchor q.geo A y) ^ 2 =
    (x-y)^2 * rate q.geo A := by
  rw [dist_anchor,mul_pow,sq_abs,sq_sqrt (rate_nonneg ..)]

private lemma line :
    IsGeoLine (fun t => q.vocal.draw ((q.draft A N c).point t)) := by
  intro t u
  rw [(q.valid.vocal.isometry _).dist_eq,(q.valid.vocal.isometry _).dist_eq,
    ← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,sq_abs]
  simp only [draft,stripe,RayBeam.tens,dist_tens_sq,anchor_sq]
  ring

private lemma keel (z : ℝ) :
    GeoParallel (fun t => q.vocal.draw ((q.draft A N c).point t))
      (q.vocal.draw ((q.ballast A N c).point z)) := by
  refine parallel (q.line A N c) (fun t => ?_)
  have h : (q.ballast A N c).point z =
      anchor q.geo A (c*z) ⊗ₑ anchor q.geo N 0 := by rw [anchor_zero]; rfl
  simp only [(q.valid.vocal.isometry _).dist_eq,h,draft,stripe,RayBeam.tens,
    dist_tens_sq,anchor_sq]
  ring

end

lemma realized {A : Lab K} (x : State q.geo A) :
    ∃ Y, skin (q.sing x) = Finish.mk Y := by
  obtain ⟨Y,h⟩ := q.valid.realized x
  exact ⟨Y, by rw [skin,as_sing]; exact h.symm⟩

variable (m : Micro) (s : Side) {B : Row (FB C)}

structure Frost (r : Pin (q.row (A.prod N)) B) : Prop where
  mass : Normal.tail (latitude m (q.draft A N c).variance) ≤ B.dim
  polar {t} : 0 ≤ t →
    s.LE (r.crop s (q.sing ((q.draft A N c).point t)))
      (shift 0 (-s.orient (drift m (q.draft A N c).variance) * t))
  both (t : ℝ) :
    let z := q.sing ((q.ballast A N c).point t)
    r.crop .pos z = r.crop .neg z

lemma frost [VelocityKit.{0}] :
    ∃ (B : Row (FB C)) (r : Pin (q.row (A.prod N)) B), q.Frost A N c m s r := by
  let := q.valid.scalar
  let a := q.draft A N c
  obtain ⟨B,r,hm,hp,hb⟩ := polarCell (sqrt_nonneg a.variance) (latitude m a.variance) s
    (fun t => q.sing (a.point t))
    (by simp only [as_sing]; exact q.line A N c)
    (by rw [a.start,q.sing₀]) (fun _ => q.realized _)
    (by rw [as_sing,as_sing,q.valid.vocal.disp,a.start,dist_comm,
      ← a.variance_eq,sq_sqrt a.variance_nonneg])
  refine ⟨B,r,hm, ?_, ?_⟩
  · intro t ht
    have h : drift m (q.draft A N c).variance = √(a.variance) * latitude m a.variance := by
      change drift m a.variance = _
      rw [latitude,mul_left_comm,← pow_two,sq_sqrt a.variance_nonneg]; rfl
    rw [h]; exact hp _ ht
  · intro t
    exact hb _ (by simp only [as_sing]; exact q.keel A N c t) (q.realized _)

variable {A N c} {L : Lab K}

def dress (r : Pin (q.row (A.prod N)) B) (x : State q.geo ((A.prod N).prod L)) :=
  (r.withRight (q.row L)).crop s ((system C).act (q.tandem _ _).symm (q.sing x))

lemma dress_pair (r : Pin (q.row (A.prod N)) B) (x : State q.geo (A.prod N))
    (y : State q.geo L) :
    q.dress s r (x ⊗ₑ y) = (system C).mul (r.crop s (q.sing x)) (q.sing y) := by
  rw [dress,sing_pair,LMS.act_symm_act,Pin.crop_mul]

variable {q m s} {r : Pin (q.row (A.prod N)) B}

lemma Frost.pole (hr : q.Frost A N c m s r) (L : Lab K) :
    Pole m (wind q.geo A N L c) s (q.dress s r) := by
  have var : (wind q.geo A N L c).variance = (q.draft A N c).variance :=
    add_zero _
  refine ⟨?_, ?_, ?_⟩
  · intro x y b
    rw [var,mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right hr.mass (gap_nonneg ..))
    unfold dress
    rw [← Pin.crop_shift]
    have h := (r.withRight (q.row L)).gap_crop s
      ((system C).act (q.tandem _ _).symm (q.sing x))
      (shift ((system C).act (q.tandem _ _).symm (q.sing y)) b)
    rw [Row.dim_mul,Row.dim_mul,q.dim,q.dim,mul_one,mul_one,one_mul] at h
    refine h.trans ?_
    rw [← LMS.act_shift,LMS.gap_act,q.panel.cost]
  · intro t ht
    rw [var]
    rw [show (wind q.geo A N L c).point t =
      (q.draft A N c).point t ⊗ₑ (0 : State q.geo L) from rfl]
    rw [dress_pair, dress,q.sing₀,q.sing₀,LMS.act_zero,Pin.crop_0]
    rw [← (system C).mul_zero_zero B (q.row L), ← LMS.shift_mul]
    cases s <;> exact (system C).mul_mono (hr.polar ht) le_rfl
  · intro x y t ht
    unfold dress
    rw [q.panel.geo x y ht,LMS.act_interp]
    exact Pin.bends _ _ _ _ ht

lemma Frost.interpolates (hr : q.Frost A N c m s r) {t u} (ht : 0 ≤ t) (hu : t ≤ u) :
    interp 0 (r.crop s (q.sing ((q.ballast A N c).point u))) (u⁻¹ * t) =
      r.crop s (q.sing ((q.ballast A N c).point t)) := by
  have h : u⁻¹ * t ∈ Set.Icc (0:ℝ) 1 := by
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg ht (ht.trans hu), div_le_one_of_le₀ hu (ht.trans hu)⟩
  let z v := q.sing ((q.ballast A N c).point v)
  have eqn (v) : r.crop .neg (z v) = r.crop s (z v) := by
    cases s; exact (hr.both _).symm; rfl
  have eqp (v) : r.crop .pos (z v) = r.crop s (z v) := (hr.both _).trans (eqn _)
  have e : interp 0 (z u) (u⁻¹*t) = z t := q.beam _ ht hu
  have hi := r.bends .pos 0 (z u) h
  have lo := r.bends .neg 0 (z u) h
  rw [e,r.crop_0,eqp,eqp] at hi
  rw [e,r.crop_0,eqn,eqn] at lo
  exact le_antisymm lo hi

end Singer

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
