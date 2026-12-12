module
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# Geodesic rays and lines

Scaled Busemann functions and their distance bounds. From completeness
we then get motion toward the ray, with an evolution variational
inequality. On the parallel set of a line, motion defines a group
of isometries with an exact distance formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

structure Ray (X : Type*) [MetricSpace X] where
  path : ℝ≥0 → X
  speed : ℝ
  dist_eq (s t : ℝ≥0) : dist (path s) (path t) = dist s t * speed

instance : CoeFun (Ray X) (fun _ => ℝ≥0 → X) := ⟨Ray.path⟩

namespace Ray
variable (r : Ray X)

theorem speed_eq : r.speed = dist (r 0) (r 1) := by
  simpa [NNReal.dist_eq] using (r.dist_eq 0 1).symm

theorem speed_nonneg : 0 ≤ r.speed := r.speed_eq ▸ dist_nonneg

@[ext] theorem ext {r r' : Ray X} (h : ∀ t, r t = r' t) : r = r' := by
  have hp := funext h
  have hs : r.speed = r'.speed := by rw [speed_eq, speed_eq, h, h]
  cases r
  cases r'
  simp_all

def map {f : X → Y} (hf : Isometry f) : Ray Y where
  path t := f (r t)
  speed := r.speed
  dist_eq s t := (hf.dist_eq _ _).trans (r.dist_eq s t)

end Ray

structure Line (X : Type*) [MetricSpace X] where
  path : ℝ → X
  speed : ℝ
  dist_eq (s t : ℝ) : dist (path s) (path t) = dist s t * speed

instance : CoeFun (Line X) (fun _ => ℝ → X) := ⟨Line.path⟩

namespace Line
variable (r : Line X)

theorem speed_eq : r.speed = dist (r 0) (r 1) := by
  simpa [Real.dist_eq] using (r.dist_eq 0 1).symm

theorem speed_nonneg : 0 ≤ r.speed := r.speed_eq ▸ dist_nonneg

@[ext] theorem ext {r r' : Line X} (h : ∀ t, r t = r' t) : r = r' := by
  have hp := funext h
  have hs : r.speed = r'.speed := by rw [speed_eq, speed_eq, h, h]
  cases r
  cases r'
  simp_all

def map {f : X → Y} (hf : Isometry f) : Line Y where
  path t := f (r t)
  speed := r.speed
  dist_eq s t := (hf.dist_eq _ _).trans (r.dist_eq s t)

end Line

namespace Ray

variable (r : Ray X)

@[simp] theorem dist_zero (t : ℝ≥0) : dist (r 0) (r t) = t * r.speed := by
  simp [r.dist_eq, NNReal.dist_eq]

/-- Scaled Busemann function, decreasing along the ray. -/
def bus (x : X) : ℝ :=
  r.speed * ⨅ t : ℝ≥0, (dist x (r t) - t * r.speed)

private theorem bdd (x : X) :
    BddBelow (Set.range (fun t : ℝ≥0 => dist x (r t) - t * r.speed)) := by
  refine ⟨-dist (r 0) x, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h := dist_triangle (r 0) x (r t)
  rw [r.dist_zero] at h
  linarith

private theorem lim (x : X) :
    Tendsto (fun t : ℝ≥0 => dist x (r t) - t * r.speed) atTop
      (𝓝 (⨅ t : ℝ≥0, (dist x (r t) - t * r.speed))) := by
  refine tendsto_atTop_ciInf ?_ (r.bdd x)
  intro s t hst
  have h := dist_triangle x (r s) (r t)
  rw [r.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst))] at h
  linarith

theorem tendsto_bus (x : X) :
    Tendsto (fun t : ℝ≥0 => r.speed * (dist x (r t) - t * r.speed)) atTop (𝓝 (r.bus x)) :=
  (r.lim x).const_mul _

theorem bus_le (x : X) (t : ℝ≥0) :
    r.bus x ≤ r.speed * (dist x (r t) - t * r.speed) :=
  mul_le_mul_of_nonneg_left (ciInf_le (r.bdd x) t) r.speed_nonneg

theorem bus_sub_le (x y : X) :
    r.bus x - r.bus y ≤ r.speed * dist x y := by
  refine le_of_tendsto ((r.tendsto_bus x).sub (r.tendsto_bus y)) (Eventually.of_forall fun t => ?_)
  have hn := r.speed_nonneg
  linear_combination r.speed * dist_triangle x y (r t)

theorem lipschitz_bus : LipschitzWith ⟨r.speed, r.speed_nonneg⟩ r.bus := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨r.bus_sub_le x y, by rw [dist_comm]; exact r.bus_sub_le y x⟩

@[fun_prop] theorem continuous_bus : Continuous r.bus := r.lipschitz_bus.continuous

@[simp] theorem bus_ray (t : ℝ≥0) : r.bus (r t) = -(t : ℝ) * r.speed ^ 2 := by
  refine tendsto_nhds_unique (r.tendsto_bus _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [r.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hs))]
  ring

@[simp] theorem bus_map {f : X → Y} (hf : Isometry f) (x : X) :
    (r.map hf).bus (f x) = r.bus x := by
  simp [bus, map, hf.dist_eq]

theorem tendsto_sq (x : X) :
    Tendsto (fun t : ℝ≥0 => (dist x (r t) ^ 2 - (t * r.speed) ^ 2) / (2 * t))
      atTop (𝓝 (r.bus x)) := by
  have htop : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.map_coe_atTop.le
  have h := (((r.lim x).pow 2).div_const 2).div_atTop htop
  suffices Tendsto (fun t : ℝ≥0 => (dist x (r t) ^ 2 - (t * r.speed) ^ 2) / (2 * t))
      atTop (𝓝 (r.bus x + 0)) by simpa
  refine ((r.tendsto_bus x).add h).congr' ?_
  filter_upwards [htop.eventually (eventually_gt_atTop 0)] with t (ht : 0 < (t : ℝ))
  field_simp
  ring

theorem dist_sq_lower (x : X) (t : ℝ≥0) :
    (t * r.speed) ^ 2 + 2 * t * r.bus x ≤ dist x (r t) ^ 2 := by
  linear_combination 2 * (t : ℝ) * r.bus_le x t + sq_nonneg (dist x (r t) - t * r.speed)

variable [Space X]

theorem bus_chord (x y : X) (u : I) :
    r.bus (chord x y u) ≤ (1 - (u : ℝ))*r.bus x + u*r.bus y := by
  refine le_of_tendsto_of_tendsto' (r.tendsto_bus _)
    (((r.tendsto_bus x).const_mul _).add ((r.tendsto_bus y).const_mul _)) ?_
  intro t
  have h := dist_chord_le x y (r t) (r t) u
  rw [chord_same] at h
  have hn := r.speed_nonneg
  linear_combination r.speed * h

theorem dist_sq_upper (x : X) (t : ℝ≥0) :
    dist x (r t) ^ 2 ≤ dist x (r 0) ^ 2 + ((t * r.speed)^2 + 2*t*r.bus x) := by
  refine ge_of_tendsto (tendsto_const_nhds.add
    (tendsto_const_nhds.add ((r.tendsto_sq x).const_mul _))) ?_
  filter_upwards [eventually_gt_atTop t] with s hs
  have hs' : (t : ℝ) < s := hs
  have hp : 0 < (s : ℝ) := t.2.trans_lt hs'
  let u : I := ⟨(t : ℝ)/s, unitInterval.div_mem t.2 hp.le hs'.le⟩
  have hut : (u : ℝ) * s = t := div_mul_cancel₀ _ hp.ne'
  have he : r t = chord (r 0) (r s) u := by
    apply eq_chord
    · rw [dist_comm, dist_zero, dist_zero, ← mul_assoc, hut]
    · rw [dist_zero, ← mul_assoc, sub_mul, one_mul, hut, r.dist_eq, NNReal.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hs'.le), neg_sub]
  rw [he]
  refine (cn _ _ _ _).trans ?_
  rw [dist_zero]
  calc
    _ ≤ dist x (r 0)^2 + u * dist x (r s)^2 -
          (1 - (u : ℝ))*u*(s*r.speed)^2 :=
      by linear_combination mul_nonneg (unitInterval.nonneg u) (sq_nonneg (dist x (r 0)))
    _ = _ := by dsimp [u]; field_simp; ring

end Ray

namespace Line

variable (l : Line X)

def pos : Ray X where
  path t := l t
  speed := l.speed
  dist_eq s t := by rw [l.dist_eq, NNReal.dist_eq, Real.dist_eq]

def neg : Ray X where
  path t := l (-(t : ℝ))
  speed := l.speed
  dist_eq s t := by
    rw [l.dist_eq, NNReal.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm]

@[simp] theorem pos_speed : l.pos.speed = l.speed := rfl
@[simp] theorem neg_speed : l.neg.speed = l.speed := rfl

@[simp] theorem pos_apply (t : ℝ≥0) : l.pos t = l t := rfl
@[simp] theorem neg_apply (t : ℝ≥0) : l.neg t = l (-(t : ℝ)) := rfl

theorem bus_add_nonneg (x : X) : 0 ≤ l.pos.bus x + l.neg.bus x := by
  refine ge_of_tendsto' ((l.pos.tendsto_bus x).add (l.neg.tendsto_bus x)) ?_
  intro t
  rw [pos_apply, neg_apply, pos_speed, neg_speed]
  have h := dist_triangle (l t) x (l (-(t : ℝ)))
  rw [l.dist_eq, Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by positivity), dist_comm _ x] at h
  have hn := l.speed_nonneg
  linear_combination l.speed * h

def parallel : Set X :=
  {x | l.pos.bus x + l.neg.bus x = 0}

@[simp] theorem pos_bus (t : ℝ) : l.pos.bus (l t) = -t*l.speed^2 := by
  refine tendsto_nhds_unique (l.pos.tendsto_bus _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop t.toNNReal] with s hs
  have hs' : t ≤ s := Real.toNNReal_le_iff_le_coe.mp hs
  rw [pos_speed, pos_apply, l.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs')]
  ring

@[simp] theorem neg_bus (t : ℝ) : l.neg.bus (l t) = t*l.speed^2 := by
  refine tendsto_nhds_unique (l.neg.tendsto_bus _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (-t).toNNReal] with s hs
  have hs' : -t ≤ s := Real.toNNReal_le_iff_le_coe.mp hs
  rw [neg_speed, neg_apply, l.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
  ring

@[simp] theorem mem_parallel (t : ℝ) : l t ∈ l.parallel := by
  simp [parallel]

theorem isClosed_parallel : IsClosed l.parallel :=
  isClosed_eq (l.pos.continuous_bus.add l.neg.continuous_bus) continuous_const

theorem geoconvex_parallel [Space X] : Geoconvex l.parallel := by
  intro x hx y hy t
  simp only [parallel, Set.mem_ofPred_eq] at hx hy ⊢
  refine le_antisymm ?_ (l.bus_add_nonneg _)
  linear_combination l.pos.bus_chord x y t + l.neg.bus_chord x y t +
    (1 - (t : ℝ))*hx + (t : ℝ)*hy

@[simp] theorem map_mem_parallel {f : X → Y} (hf : Isometry f) (x : X) :
    f x ∈ (l.map hf).parallel ↔ x ∈ l.parallel := by
  change (l.pos.map hf).bus _ + (l.neg.map hf).bus _ = 0 ↔ _
  rw [Ray.bus_map, Ray.bus_map]
  exact Iff.rfl

end Line

namespace Ray

/-! ## Motion to infinity

One can prove existence by approximating by long chords. Instead we
take a proximal step with cost the scaled Busemann function. Against
points far out, its variance inequality forces the Busemann drop to
be maximal. -/

variable (r : Ray X)

def cost (t : ℝ≥0) (x p : X) : ℝ :=
  dist x p ^ 2 + 2*t*r.bus p

private theorem cost_lower (t : ℝ≥0) (x p : X) :
    2*t*r.bus x - (t*r.speed)^2 ≤ r.cost t x p := by
  unfold cost
  linear_combination 2*(t:ℝ)*r.bus_sub_le x p + sq_nonneg (dist x p - t*r.speed)

variable [Space X]

private theorem quad_cost (t : ℝ≥0) (x : X) :
    Quad Set.univ (r.cost t x) := by
  intro a _ b _ s
  unfold cost
  linear_combination cn a b s x + 2*(t:ℝ)*r.bus_chord a b s

variable [CompleteSpace X]

theorem cost_min (t : ℝ≥0) (x : X) :
    ∃ p : X, IsMinOn (r.cost t x) Set.univ p := by
  have hb : BddBelow ((r.cost t x) '' Set.univ) := by
    refine ⟨2*t*r.bus x - (t*r.speed)^2, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    exact r.cost_lower t x p
  obtain ⟨p, -, hp⟩ := (r.quad_cost t x).exists_min Geoconvex.univ isClosed_univ.isComplete
    ⟨x, Set.mem_univ _⟩ hb (fun a => isClosed_univ.inter
      (isClosed_le (show Continuous (r.cost t x) by unfold cost; fun_prop)
        (continuous_const (y := a))))
  exact ⟨p, hp⟩

def flow (t : ℝ≥0) (x : X) : X := (r.cost_min t x).choose

private theorem flow_variance (t : ℝ≥0) (x y : X) :
    dist x (r.flow t x)^2 + 2*t*r.bus (r.flow t x) + dist (r.flow t x) y ^ 2 ≤
      dist x y ^ 2 + 2*t*r.bus y :=
  (r.quad_cost t x).variance Geoconvex.univ (Set.mem_univ _) (r.cost_min t x).choose_spec
    (Set.mem_univ _)

omit [CompleteSpace X] [Space X] in
private theorem le_of_mul_lt {a b c : ℝ} (h : ∀ s : ℝ≥0, 2*s*(a-b) ≤ c) : a ≤ b := by
  by_contra! hn
  obtain ⟨s, hs⟩ := exists_gt (max (c / (2*(a-b))) 0)
  obtain ⟨hs', hs0⟩ := max_lt_iff.mp hs
  have hx := (div_lt_iff₀ (show 0 < 2*(a-b) by linarith)).mp hs'
  specialize h ⟨s, hs0.le⟩
  change 2*s*(a-b) ≤ c at h
  linarith

private theorem flow_data (t : ℝ≥0) (x : X) :
    r.bus (r.flow t x) = r.bus x - t*r.speed^2 ∧ dist x (r.flow t x) = t*r.speed := by
  let p := r.flow t x
  change r.bus p = _ ∧ dist x p = _
  have hdrop : r.bus p ≤ r.bus x - t*r.speed^2 := by
    apply le_of_mul_lt (c := dist x (r 0)^2 - (dist x p^2 + 2*t*r.bus p))
    intro s
    have h := r.flow_variance t x (r s)
    rw [bus_ray] at h
    change dist x p^2 + 2*t*r.bus p + dist p (r s)^2 ≤ _ at h
    linear_combination h + r.dist_sq_lower p s + r.dist_sq_upper x s
  have hd2 : dist x p^2 ≤ t*(r.bus x - r.bus p) := by
    have h := r.flow_variance t x x
    rw [dist_self, dist_comm _ x] at h
    change dist x p^2 + 2*t*r.bus p + dist x p^2 ≤ _ at h
    linarith only [h]
  have hn := r.speed_nonneg
  have hs : dist x p ≤ t*r.speed := by
    have hh : dist x p^2 ≤ t*r.speed*dist x p := by
      linear_combination hd2 + (t:ℝ)*r.bus_sub_le x p
    nlinarith only [hh, show 0 ≤ t*r.speed by positivity]
  constructor
  · refine hdrop.antisymm ?_
    linear_combination r.bus_sub_le x p + r.speed*hs
  · refine hs.antisymm ?_
    rcases hn.eq_or_lt with hn|hn
    · rw [← hn, mul_zero]
      exact dist_nonneg
    apply le_of_mul_le_mul_left _ hn
    linear_combination r.bus_sub_le x p + hdrop

@[simp] theorem bus_flow (t : ℝ≥0) (x : X) :
    r.bus (r.flow t x) = r.bus x - t*r.speed^2 := (r.flow_data t x).1

@[simp] theorem dist_flow (t : ℝ≥0) (x : X) :
    dist x (r.flow t x) = t*r.speed := (r.flow_data t x).2

theorem evi (t : ℝ≥0) (x y : X) :
    dist (r.flow t x) y ^ 2 ≤ dist x y ^ 2 + 2*t*(r.bus y - r.bus x) + (t*r.speed)^2 := by
  have h := r.flow_variance t x y
  rw [bus_flow, dist_flow] at h
  linear_combination h

theorem eq_flow {t : ℝ≥0} {x y : X} (hd : dist x y ≤ t*r.speed)
    (hb : r.bus y ≤ r.bus x - t*r.speed^2) : y = r.flow t x := by
  symm
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((r.evi _ _ _).trans ?_) le_rfl
  linear_combination pow_le_pow_left₀ dist_nonneg hd 2 + 2*(t:ℝ)*hb

@[simp] theorem flow_zero (x : X) : r.flow 0 x = x :=
  (r.eq_flow (by simp) (by simp)).symm

theorem flow_add (s t : ℝ≥0) (x : X) :
    r.flow (s + t) x = r.flow t (r.flow s x) := by
  symm
  apply r.eq_flow
  · simpa [add_mul] using dist_triangle x (r.flow s x) (r.flow t (r.flow s x))
  · rw [bus_flow, bus_flow, NNReal.coe_add, add_mul]
    exact le_of_eq (by ring)

@[simp] theorem dist_flow_time (s t : ℝ≥0) (x : X) :
    dist (r.flow s x) (r.flow t x) = dist s t * r.speed := by
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t s (le_of_not_ge h)
  obtain ⟨u, rfl⟩ := exists_add_of_le h
  rw [flow_add, dist_flow, NNReal.dist_eq, NNReal.coe_add]
  rw [show (s:ℝ) - ((s:ℝ) + u) = -(u:ℝ) by ring, abs_neg, abs_of_nonneg (show 0 ≤ (u:ℝ) from u.2)]

theorem dist_flow_le (t : ℝ≥0) (x y : X) :
    dist (r.flow t x) (r.flow t y) ≤ dist x y := by
  refine le_of_sq_le_sq ((r.evi _ _ _).trans ?_) dist_nonneg
  rw [bus_flow, dist_comm x]
  have h := r.evi t y x
  rw [dist_comm y x] at h
  linear_combination h

theorem lipschitz_flow (t : ℝ≥0) : LipschitzWith 1 (r.flow t) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using r.dist_flow_le t x y

@[simp] theorem flow_ray (s t : ℝ≥0) :
    r.flow t (r s) = r (s+t) := by
  symm
  apply r.eq_flow
  · rw [r.dist_eq, NNReal.dist_eq, NNReal.coe_add,
      show (s:ℝ) - ((s:ℝ) + t) = -(t:ℝ) by ring, abs_neg, abs_of_nonneg (by positivity)]
  · rw [bus_ray, bus_ray, NNReal.coe_add]
    exact le_of_eq (by ring)

theorem flow_map [Space Y] [CompleteSpace Y] {f : X → Y} (hf : Isometry f)
    (t : ℝ≥0) (x : X) :
    (r.map hf).flow t (f x) = f (r.flow t x) := by
  symm
  apply eq_flow
  · rw [hf.dist_eq, dist_flow]
    exact le_rfl
  · rw [bus_map, bus_map, bus_flow]
    exact le_rfl

def fromPoint (x : X) : Ray X where
  path t := r.flow t x
  speed := r.speed
  dist_eq s t := r.dist_flow_time s t x

end Ray

@[fun_prop] theorem Ray.continuous (r : Ray X) : Continuous r.path :=
  (LipschitzWith.of_dist_le_mul (K := ⟨r.speed, r.speed_nonneg⟩) fun s t => by
    rw [r.dist_eq, mul_comm]
    exact le_rfl).continuous

@[fun_prop] theorem Line.continuous (l : Line X) : Continuous l.path :=
  (LipschitzWith.of_dist_le_mul (K := ⟨l.speed, l.speed_nonneg⟩) fun s t => by
    rw [l.dist_eq, mul_comm]
    exact le_rfl).continuous

@[fun_prop] theorem Ray.continuous_flow [Space X] [CompleteSpace X] (r : Ray X) :
    Continuous (fun p : ℝ≥0 × X => r.flow p.1 p.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1 r.lipschitz_flow
    (fun x => (r.fromPoint x).continuous)

namespace Line

variable [Space X] [CompleteSpace X] (l : Line X)

/-- Shift along an oriented line direction. On the parallel set,
these contractions form an isometric action. -/
def shift (t : ℝ) : X → X :=
  if 0 ≤ t then l.pos.flow t.toNNReal else l.neg.flow (-t).toNNReal

@[simp] theorem shift_zero (x : X) : l.shift 0 x = x := by simp [shift]

theorem shift_pos (t : ℝ≥0) : l.shift t = l.pos.flow t := by
  simp [shift]

theorem shift_neg (t : ℝ≥0) : l.shift (-(t:ℝ)) = l.neg.flow t := by
  rcases eq_or_ne t 0 with h|h
  · subst t; ext; simp
  · have ht : 0 < (t:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h)
    rw [shift, ite_eq_right (by linarith), neg_neg, Real.toNNReal_coe]

theorem signs (t : ℝ) : (∃ s : ℝ≥0, t = s) ∨ (∃ s : ℝ≥0, t = -(s:ℝ)) := by
  rcases le_total 0 t with h|h
  · exact .inl ⟨⟨t, h⟩, rfl⟩
  · exact .inr ⟨⟨-t, neg_nonneg.mpr h⟩, (neg_neg t).symm⟩

@[simp] theorem dist_shift (t : ℝ) (x : X) :
    dist x (l.shift t x) = |t| * l.speed := by
  rcases signs t with ⟨s, rfl⟩|⟨s, rfl⟩
  · rw [shift_pos, Ray.dist_flow, pos_speed, abs_of_nonneg (by positivity)]
  · rw [shift_neg, Ray.dist_flow, neg_speed, abs_neg, abs_of_nonneg (by positivity)]

theorem lipschitz_shift (t : ℝ) : LipschitzWith 1 (l.shift t) := by
  unfold shift
  split <;> exact Ray.lipschitz_flow _ _

theorem pos_bus_shift_le (t : ℝ) (x : X) :
    l.pos.bus (l.shift t x) ≤ l.pos.bus x - t*l.speed^2 := by
  rcases signs t with ⟨s, rfl⟩|⟨s, rfl⟩
  · rw [shift_pos, Ray.bus_flow, pos_speed]
  · have h := l.pos.bus_sub_le (l.shift (-(s:ℝ)) x) x
    rw [dist_comm, dist_shift, abs_neg, abs_of_nonneg (by positivity), pos_speed] at h
    linear_combination h

theorem neg_bus_shift_le (t : ℝ) (x : X) :
    l.neg.bus (l.shift t x) ≤ l.neg.bus x + t*l.speed^2 := by
  rcases signs t with ⟨s, rfl⟩|⟨s, rfl⟩
  · have h := l.neg.bus_sub_le (l.shift s x) x
    rw [dist_comm, dist_shift, abs_of_nonneg (by positivity), neg_speed] at h
    linear_combination h
  · rw [shift_neg, Ray.bus_flow, neg_speed, neg_mul]
    exact le_rfl

variable {x y : X}

theorem shift_mem (hx : x ∈ l.parallel) (t : ℝ) : l.shift t x ∈ l.parallel := by
  simp only [parallel, Set.mem_ofPred_eq] at hx ⊢
  linarith [l.bus_add_nonneg (l.shift t x),
    l.neg_bus_shift_le t x, l.pos_bus_shift_le t x]

theorem bus_shift (hx : x ∈ l.parallel) (t : ℝ) :
    l.pos.bus (l.shift t x) = l.pos.bus x - t*l.speed^2 := by
  simp only [parallel, Set.mem_ofPred_eq] at hx
  linarith [l.bus_add_nonneg (l.shift t x),
    l.neg_bus_shift_le t x, l.pos_bus_shift_le t x]

private theorem sq_le (hx : x ∈ l.parallel) (hy : y ∈ l.parallel) (t : ℝ) :
    dist (l.shift t x) y ^ 2 ≤
      dist x y ^ 2 + 2*t*(l.pos.bus y - l.pos.bus x) + (t*l.speed)^2 := by
  rcases signs t with ⟨s, rfl⟩|⟨s, rfl⟩
  · rw [shift_pos]
    exact Ray.evi _ _ _ _
  · rw [shift_neg]
    have h := l.neg.evi s x y
    rw [neg_speed] at h
    simp only [parallel, Set.mem_ofPred_eq] at hx hy
    linear_combination h + 2*(s:ℝ)*hy - 2*(s:ℝ)*hx

theorem shift_add (hx : x ∈ l.parallel) (s t : ℝ) :
    l.shift (s+t) x = l.shift t (l.shift s x) := by
  symm
  apply dist_le_zero.mp
  have h := l.sq_le (l.shift_mem hx s) (l.shift_mem hx (s+t)) t
  have h' := l.sq_le hx (l.shift_mem hx (s+t)) s
  rw [l.bus_shift hx, l.bus_shift hx] at h
  rw [dist_shift, mul_pow |s+t|, sq_abs, l.bus_shift hx] at h'
  refine le_of_sq_le_sq ?_ le_rfl
  linear_combination h + h'

theorem dist_shift_sq (hx : x ∈ l.parallel) (hy : y ∈ l.parallel) (t : ℝ) :
    dist (l.shift t x) y ^ 2 =
      dist x y ^ 2 + 2*t*(l.pos.bus y - l.pos.bus x) + (t*l.speed)^2 := by
  refine (l.sq_le hx hy t).antisymm ?_
  have h := l.sq_le (l.shift_mem hx t) hy (-t)
  rw [← l.shift_add hx, add_neg_cancel, shift_zero, l.bus_shift hx] at h
  linear_combination h

theorem dist_shift_shift (hx : x ∈ l.parallel) (hy : y ∈ l.parallel) (t : ℝ) :
    dist (l.shift t x) (l.shift t y) = dist x y := by
  apply le_antisymm
  · simpa using (l.lipschitz_shift t).dist_le_mul x y
  · simpa [← l.shift_add hx, ← l.shift_add hy] using
      (l.lipschitz_shift (-t)).dist_le_mul (l.shift t x) (l.shift t y)

@[simp] theorem shift_line (s t : ℝ) :
    l.shift t (l s) = l (s+t) := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ?_ le_rfl
  rw [l.dist_shift_sq (l.mem_parallel _) (l.mem_parallel _), l.dist_eq, Real.dist_eq, mul_pow,
      sq_abs, pos_bus, pos_bus]
  exact le_of_eq (by ring)

theorem dist_shift_time (hx : x ∈ l.parallel) (s t : ℝ) :
    dist (l.shift s x) (l.shift t x) = dist s t * l.speed := by
  rw [← l.dist_shift_shift (l.shift_mem hx s) (l.shift_mem hx t) (-s),
      ← l.shift_add hx, ← l.shift_add hx, add_neg_cancel, shift_zero, dist_shift,
      dist_comm s t, Real.dist_eq, sub_eq_add_neg]

@[fun_prop] theorem continuous_shift : Continuous (fun p : ℝ × X => l.shift p.1 p.2) := by
  unfold shift
  simp only [ite_apply]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_fst ?_
  intro p h
  simp [← h]

theorem shift_map [Space Y] [CompleteSpace Y] {f : X → Y} (hf : Isometry f)
    (t : ℝ) (x : X) :
    (l.map hf).shift t (f x) = f (l.shift t x) := by
  unfold shift
  split
  · exact l.pos.flow_map hf _ x
  · exact l.neg.flow_map hf _ x

/-- A single positive return time detects the parallel set. -/
theorem mem_parallel_iff_return {t : ℝ} (ht : 0 < t) :
    x ∈ l.parallel ↔ l.shift (-t) (l.shift t x) = x := by
  refine ⟨fun hx => by rw [← l.shift_add hx, add_neg_cancel, shift_zero], ?_⟩
  intro h
  let u : ℝ≥0 := ⟨t, ht.le⟩
  change l.shift (-(u:ℝ)) (l.shift u x) = x at h
  rw [shift_neg, shift_pos] at h
  have hb := l.neg.bus_flow u (l.pos.flow u x)
  have hp := l.pos.evi u x (l 0)
  have hn := l.neg.evi u (l.pos.flow u x) (l 0)
  rw [h, neg_speed] at hb
  rw [pos_bus, pos_speed] at hp
  rw [h, neg_bus, neg_speed] at hn
  simp only [parallel, Set.mem_ofPred_eq]
  refine le_antisymm ?_ (l.bus_add_nonneg _)
  have hu : 0 < (u : ℝ) := ht
  apply le_of_mul_le_mul_left _ (show 0 < 2*(u:ℝ) by positivity)
  linear_combination hp + hn + 2*(u:ℝ)*hb

end Line
