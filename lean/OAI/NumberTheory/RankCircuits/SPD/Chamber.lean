module

public import OAI.NumberTheory.RankCircuits.SPD.Double
public import OAI.NumberTheory.RankCircuits.SPD.Binary
public import OAI.NumberTheory.RankCircuits.SPD.Horo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open Real (exp)
open Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

@[ext] structure Chamber (n : Type*) where
  row : SPD (Fin 2)
  c : SPD n

@[ext] structure Panel (n : Type*) where
  a : ℝ
  b : ℝ
  c : SPD n

namespace Chamber

variable (p q : Chamber n)

instance : Zero (Chamber n) := ⟨1, 1⟩
omit [Fintype n] in
@[simp] theorem row_zero : (0 : Chamber n).row = 1 := rfl
omit [Fintype n] in
@[simp] theorem c_zero : (0 : Chamber n).c = 1 := rfl

def dsq : ℝ := p.row.dsq q.row + p.c.dsq q.c / 2

def chord (t : ℝ) : Chamber n := ⟨p.row.chord q.row t, p.c.chord q.c t⟩

def double : SPD ((Fin 2 ⊕ Fin 2) ⊕ n) := (p.row.block p.row).block p.c

theorem dsq_double : p.double.dsq q.double = 2 * p.dsq q := by
  simp [double, dsq, SPD.dsq_block]; ring

@[simp] theorem dsq_self : p.dsq p = 0 := by simp [dsq]

theorem dsq_nonneg : 0 ≤ p.dsq q := add_nonneg (SPD.dsq_nonneg ..)
  (div_nonneg (SPD.dsq_nonneg ..) (by norm_num))

theorem double_injective : Function.Injective (double (n := n)) := by
  intro p q h
  exact Chamber.ext (congr(($h).first.first)) (congr(($h).second))

instance : MetricSpace (Chamber n) where
  dist p q := dist p.double q.double / √2
  dist_self p := by simp
  dist_comm p q := by rw [dist_comm]
  dist_triangle p q r := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle ..) (by positivity)
  eq_of_dist_eq_zero := by
    simp; exact fun h => double_injective h

theorem dist_sq : dist p q ^ 2 = p.dsq q := by
  change (dist p.double q.double / √2)^2 = _
  rw [div_pow, SPD.dist_sq, dsq_double]
  norm_num

theorem dist_eq : dist p q = √(p.dsq q) := by rw [← dist_sq, Real.sqrt_sq dist_nonneg]

theorem dist_row : dist p.row q.row ≤ dist p q := by
  rw [dist_eq, SPD.dist_eq]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (div_nonneg (SPD.dsq_nonneg ..) (by norm_num)))

theorem dist_c : dist p.c q.c ≤ 2 * dist p q := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [SPD.dist_sq, mul_pow, dist_sq, dsq]
  linarith [p.row.dsq_nonneg q.row, p.c.dsq_nonneg q.c]

@[fun_prop] theorem continuous_row : Continuous (row (n := n)) :=
  (show LipschitzWith 1 _ from LipschitzWith.of_dist_le_mul fun p q => by
    simpa using dist_row p q).continuous

@[fun_prop] theorem continuous_c : Continuous (c (n := n)) :=
  (show LipschitzWith 2 _ from LipschitzWith.of_dist_le_mul fun p q => by
    simpa using dist_c p q).continuous

variable {α : Type*} [TopologicalSpace α]

@[fun_prop] theorem continuous_mk {r : α → SPD (Fin 2)} {c : α → SPD n}
    (hr : Continuous r) (hc : Continuous c) :
    Continuous fun x => mk (r x) (c x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : Continuous fun y => dist (mk (r y) (c y)) (mk (r x) (c x)) := by
    simp only [dist_eq, dsq]; fun_prop
  simpa using h.tendsto x

instance : ProperSpace (Chamber n) where
  isCompact_closedBall p R := by
    refine (((isCompact_closedBall p.row R).prod (isCompact_closedBall p.c (2*R))).image
      (continuous_mk continuous_fst continuous_snd)).of_isClosed_subset
        Metric.isClosed_closedBall ?_
    intro q h
    rw [Metric.mem_closedBall] at h
    exact ⟨(q.row,q.c), ⟨(q.dist_row p).trans h, (q.dist_c p).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))⟩, rfl⟩

theorem row_chord (t : ℝ) : (p.chord q t).row = p.row.chord q.row t := rfl
theorem c_chord (t : ℝ) : (p.chord q t).c = p.c.chord q.c t := rfl

@[simp] theorem chord_zero : p.chord q 0 = p := by simp [chord]
@[simp] theorem chord_one : p.chord q 1 = q := by simp [chord]
@[simp] theorem chord_self (t : ℝ) : p.chord p t = p := by simp [chord]

theorem chord_chord (s t u : ℝ) :
    (p.chord q s).chord (p.chord q t) u = p.chord q ((1-u)*s+u*t) := by
  simp [chord, SPD.chord_chord]

theorem chord_comm (t : ℝ) : p.chord q t = q.chord p (1-t) :=
  Chamber.ext (SPD.chord_comm ..) (SPD.chord_comm ..)

theorem dsq_chord (s t : ℝ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q := by
  simp only [dsq, chord, SPD.dsq_chord]; ring

@[simp] theorem dsq_eq_zero : p.dsq q = 0 ↔ p = q := by simp [← dist_sq]

theorem dsq_comm : p.dsq q = q.dsq p := by rw [← dist_sq, ← dist_sq, dist_comm]

theorem dsq_chord_right (t : ℝ) : p.dsq (p.chord q t) = t^2 * p.dsq q := by
  simpa using p.dsq_chord q 0 t

theorem dist_chord (s t : ℝ) : dist (p.chord q s) (p.chord q t) = |t-s| * dist p q := by
  rw [dist_eq, dsq_chord, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← dist_eq]

@[fun_prop] theorem continuous_dsq {p q : α → Chamber n}
    (hp : Continuous p) (hq : Continuous q) : Continuous fun x => (p x).dsq (q x) := by
  simp only [← dist_sq]; fun_prop

@[fun_prop] theorem continuous_chord {p q : α → Chamber n} {t : α → ℝ}
    (hp : Continuous p) (hq : Continuous q) (ht : Continuous t) :
    Continuous fun x => (p x).chord (q x) (t x) := by unfold chord; fun_prop

def panel : Panel n := ⟨p.row.logH, p.row.logV, p.c⟩

end Chamber

namespace Panel

variable (p q : Panel n)

section
omit [Fintype n]
instance : Zero (Panel n) := ⟨0,0,1⟩
@[simp] theorem a_zero : (0 : Panel n).a = 0 := rfl
@[simp] theorem b_zero : (0 : Panel n).b = 0 := rfl
@[simp] theorem c_zero : (0 : Panel n).c = 1 := rfl
end

def dsq : ℝ := (q.a-p.a)^2 + (q.b-p.b)^2 + p.c.dsq q.c / 2
def chord (t : ℝ) : Panel n :=
  ⟨(1-t)*p.a+t*q.a, (1-t)*p.b+t*q.b, p.c.chord q.c t⟩

section
omit [Fintype n] [DecidableEq n]

def chamber (θ : ℝ) : Chamber n := ⟨SPD.hv p.a p.b θ, p.c⟩

@[simp] theorem panel_chamber (θ : ℝ) : (p.chamber θ).panel = p := by
  simp [chamber, Chamber.panel]

theorem chamber_panel (x : Chamber n) : x.panel.chamber x.row.theta = x := by
  simp [chamber, Chamber.panel, SPD.hv_coords]

@[simp] theorem theta_chamber (θ : ℝ) : (p.chamber θ).row.theta = θ := SPD.theta_hv ..

theorem chamber_injective (θ : ℝ) : Function.Injective fun p : Panel n => p.chamber θ :=
  (Function.LeftInverse.injective (g := Chamber.panel) (fun _ => panel_chamber ..))
end

omit [Fintype n] in
@[simp] theorem chamber_origin : (0 : Panel n).chamber 0 = 0 :=
  Chamber.ext SPD.hv_origin rfl

theorem dsq_chamber (θ : ℝ) : (p.chamber θ).dsq (q.chamber θ) = p.dsq q := by
  simp [dsq, Chamber.dsq, chamber, SPD.dsq_hv]

theorem chamber_chord (t θ : ℝ) :
    (p.chord q t).chamber θ = (p.chamber θ).chord (q.chamber θ) t := by
  simp [chord, chamber, Chamber.chord, SPD.chord_hv]

instance : MetricSpace (Panel n) := .induced _ (chamber_injective 0) inferInstance

theorem dist_sq : dist p q ^ 2 = p.dsq q := by
  simpa [dsq_chamber] using! (p.chamber 0).dist_sq (q.chamber 0)

theorem dist_eq : dist p q = √(p.dsq q) := by rw [← dist_sq, Real.sqrt_sq dist_nonneg]

theorem dist_chamber (θ : ℝ) : dist (p.chamber θ) (q.chamber θ) = dist p q := by
  rw [Chamber.dist_eq, dist_eq, dsq_chamber]

theorem dsq_panel (x y : Chamber n) : x.panel.dsq y.panel ≤ x.dsq y :=
  add_le_add (SPD.coord_le_dsq ..) le_rfl

theorem dist_panel (x y : Chamber n) : dist x.panel y.panel ≤ dist x y := by
  rw [dist_eq, Chamber.dist_eq]
  exact Real.sqrt_le_sqrt (dsq_panel ..)

@[fun_prop] theorem continuous_panel : Continuous (Chamber.panel (n := n)) :=
  (show LipschitzWith 1 _ from LipschitzWith.of_dist_le_mul fun x y => by
    simpa using dist_panel x y).continuous

instance : ProperSpace (Panel n) where
  isCompact_closedBall p R := by
    refine ((isCompact_closedBall (p.chamber 0) R).image continuous_panel).of_isClosed_subset
      Metric.isClosed_closedBall ?_
    exact fun q h => ⟨q.chamber 0, h, panel_chamber ..⟩

theorem isometry_chamber (θ : ℝ) : Isometry fun p : Panel n => p.chamber θ :=
  Isometry.of_dist_eq (fun p q => dist_chamber p q θ)

@[fun_prop] theorem continuous_a : Continuous (a (n := n)) := by
  have h := SPD.continuous_logH.comp (Chamber.continuous_row.comp
    (isometry_chamber (n := n) 0).continuous)
  simpa [Function.comp_def, chamber] using h

@[fun_prop] theorem continuous_b : Continuous (b (n := n)) := by
  have h := SPD.continuous_logV.comp (Chamber.continuous_row.comp
    (isometry_chamber (n := n) 0).continuous)
  simpa [Function.comp_def, chamber] using h

@[fun_prop] theorem continuous_c : Continuous (c (n := n)) :=
  Chamber.continuous_c.comp (isometry_chamber 0).continuous

variable {α : Type*} [TopologicalSpace α]

@[fun_prop] theorem continuous_mk {a b : α → ℝ} {c : α → SPD n}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x => mk (a x) (b x) (c x) := by
  rw [(isometry_chamber 0).isEmbedding.continuous_iff]
  simp only [Function.comp_def, chamber]
  fun_prop

@[fun_prop] theorem continuous_chamber {p : α → Panel n} {θ : α → ℝ}
    (hp : Continuous p) (ht : Continuous θ) :
    Continuous fun x => (p x).chamber (θ x) := by unfold chamber; fun_prop

@[simp] theorem dsq_self : p.dsq p = 0 := by simp [← dist_sq]
theorem dsq_nonneg : 0 ≤ p.dsq q := by rw [← dist_sq]; positivity

theorem dsq_chord (s t : ℝ) :
    (p.chord q s).dsq (p.chord q t) = (t-s)^2 * p.dsq q := by
  rw [← dsq_chamber _ _ 0, chamber_chord, chamber_chord, Chamber.dsq_chord, dsq_chamber]

@[simp] theorem chord_zero : p.chord q 0 = p := by simp [chord]
@[simp] theorem chord_one : p.chord q 1 = q := by simp [chord]
@[simp] theorem chord_self (t : ℝ) : p.chord p t = p := by
  apply chamber_injective 0; simp [chamber_chord]

theorem chord_chord (s t u : ℝ) :
    (p.chord q s).chord (p.chord q t) u = p.chord q ((1-u)*s+u*t) := by
  apply chamber_injective 0; simp [chamber_chord, Chamber.chord_chord]

theorem chord_comm (t : ℝ) : p.chord q t = q.chord p (1-t) := by
  apply chamber_injective 0
  dsimp only
  rw [chamber_chord, chamber_chord, Chamber.chord_comm]

@[simp] theorem dsq_eq_zero : p.dsq q = 0 ↔ p = q := by simp [← dist_sq]

theorem dsq_comm : p.dsq q = q.dsq p := by rw [← dist_sq, ← dist_sq, dist_comm]

theorem dsq_chord_right (t : ℝ) : p.dsq (p.chord q t) = t^2 * p.dsq q := by
  simpa using p.dsq_chord q 0 t

theorem dist_chord (s t : ℝ) : dist (p.chord q s) (p.chord q t) = |t-s| * dist p q := by
  rw [dist_eq, dsq_chord, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← dist_eq]

@[fun_prop] theorem continuous_dsq {p q : α → Panel n}
    (hp : Continuous p) (hq : Continuous q) : Continuous fun x => (p x).dsq (q x) := by
  simp only [← dist_sq]; fun_prop

@[fun_prop] theorem continuous_chord {p q : α → Panel n} {t : α → ℝ}
    (hp : Continuous p) (hq : Continuous q) (ht : Continuous t) :
    Continuous fun x => (p x).chord (q x) (t x) := by unfold chord; fun_prop

/-- Interchange clocks. -/
def swap : Panel n := ⟨p.b, p.a, p.c⟩

omit [Fintype n] [DecidableEq n] in
@[simp] theorem swap_swap : p.swap.swap = p := rfl

omit [Fintype n] in
@[simp] theorem swap_zero : (0 : Panel n).swap = 0 := rfl

theorem swap_chord (t : ℝ) : (p.chord q t).swap = p.swap.chord q.swap t := rfl

theorem dsq_swap : p.swap.dsq q.swap = p.dsq q := by simp [swap, dsq, add_comm]

@[fun_prop] theorem continuous_swap : Continuous (swap (n := n)) := by unfold swap; fun_prop

theorem abs_a_sub_le : |p.a - q.a| ≤ dist p q := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [sq_abs, dist_sq, dsq_comm, dsq]
  linarith [q.c.dsq_nonneg p.c, sq_nonneg (p.b-q.b)]

theorem abs_b_sub_le : |p.b - q.b| ≤ dist p q := by
  simpa only [dist_eq, dsq_swap] using! p.swap.abs_a_sub_le q.swap

theorem dist_c : dist p.c q.c ≤ 2 * dist p q := (p.chamber 0).dist_c (q.chamber 0)

/-! ## Vertical prices and their gradient flow lines -/

def price (x : n → ℝ) : ℝ := exp p.b * p.c.eval x

/-- Gradient line of log price at nonzero x. -/
def flow (x : n → ℝ) (t : ℝ) : Panel n := ⟨p.a, p.b+t, p.c.arrow x (2*t)⟩

section
omit [DecidableEq n]

theorem price_nonneg (x : n → ℝ) : 0 ≤ p.price x :=
  mul_nonneg (Real.exp_pos _).le (p.c.eval_nonneg _)

theorem price_pos {x : n → ℝ} (hx : x ≠ 0) : 0 < p.price x :=
  mul_pos (Real.exp_pos _) (p.c.eval_pos hx)

@[simp] theorem price_zero : p.price 0 = 0 := by simp [price]

theorem price_smul (x : n → ℝ) (t : ℝ) :
    p.price (t • x) = t^2 * p.price x := by simp [price, SPD.eval_smul, mul_left_comm]

@[simp] theorem flow_zero (x : n → ℝ) : p.flow x 0 = p := by simp [flow]

theorem flow_add (x : n → ℝ) (s t : ℝ) : p.flow x (s+t) = (p.flow x s).flow x t := by
  simp [flow, mul_add, SPD.arrow_add, add_assoc]

theorem price_flow (x : n → ℝ) (t : ℝ) :
    (p.flow x t).price x = exp (3*t) * p.price x := by
  simp only [flow, price, SPD.eval_arrow_self, ← mul_assoc, ← Real.exp_add]; ring_nf

end

theorem dsq_flow {x : n → ℝ} (hx : x ≠ 0) (s t : ℝ) :
    (p.flow x s).dsq (p.flow x t) = 3 * (t-s)^2 := by
  simp [flow, dsq, SPD.dsq_arrow p.c hx]; ring

theorem chord_flow (x : n → ℝ) (s t u : ℝ) :
    (p.flow x s).chord (p.flow x t) u = p.flow x ((1-u)*s+u*t) := by
  simp only [flow, chord, SPD.chord_arrow]; ring_nf

@[fun_prop] theorem continuous_price {p : α → Panel n} {x : α → n → ℝ}
    (hp : Continuous p) (hx : Continuous x) : Continuous fun i => (p i).price (x i) := by
  unfold price; fun_prop

@[fun_prop] theorem continuous_flow_const {p : α → Panel n} {t : α → ℝ} (x : n → ℝ)
    (hp : Continuous p) (ht : Continuous t) : Continuous fun i => (p i).flow x (t i) := by
  unfold flow; fun_prop

theorem horo_le {f : Panel n → ℝ} {x : n → ℝ}
    (hc : ∀ p q : Panel n, ∀ t ∈ Set.Icc (0:ℝ) 1, f (p.chord q t) ≤ (1-t) * f p + t * f q)
    (hb : ∀ R, ∃ K, ∀ p : Panel n, p.price x ≤ R → f p ≤ K)
    {q p : Panel n} (h : q.price x ≤ p.price x) : f q ≤ f p := by
  let r : Panel n := ⟨p.a,p.b,q.c.scale (q.b-p.b)⟩
  apply le_trans (b := f r)
  · obtain ⟨K,hK⟩ := hb (q.price x)
    suffices f (r.chord q 1) ≤ f (r.chord q 0) by simpa
    apply SPD.ray_le (f := fun s => f (r.chord q s)) (K := K) _ _ zero_le_one
    · intro s _ t ht
      simpa only [chord_chord, mul_zero, zero_add] using hc (r.chord q 0) (r.chord q s) t ht
    · intro s _
      apply hK
      have e := q.c.chord_scale q.c (q.b-p.b) 0 s
      rw [SPD.scale_zero, SPD.chord_self] at e
      simp only [price, chord, r, e, SPD.eval_scale, ← mul_assoc, ← Real.exp_add]
      apply le_of_eq; ring_nf
  · apply SPD.horo_le (x := x) (f := fun c => f ⟨p.a,p.b,c⟩)
      (q := r.c) (p := p.c)
    · intro c d t ht
      have h' := hc ⟨p.a,p.b,c⟩ ⟨p.a,p.b,d⟩ t ht
      simpa [chord, ← add_mul] using h'
    · intro R
      obtain ⟨K,hK⟩ := hb (exp p.b * R)
      exact ⟨K, fun c hc => hK _ (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)⟩
    · apply le_of_mul_le_mul_left _ (Real.exp_pos p.b)
      simpa only [r, SPD.eval_scale, ← mul_assoc, ← Real.exp_add, add_sub_cancel, price] using h

end Panel
end OAI.NumberTheory.RankCircuits
