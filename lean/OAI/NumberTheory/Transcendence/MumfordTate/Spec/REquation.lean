module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RTidy
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJordan
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
public import Mathlib.Tactic.Module
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Comparison of harmonic metrics: differential equation

Rename Euler velocity `T`. Compare to `t^Y` by renormalizing on the left
by `t^(-p Y)`, on the right by `t^(-q Y)`, where `p+q=1`. The resulting
function `g` satisfies a useful equation of the form

    (D - 1 - q adY)(D + p adY) g - adF adE g = quadratics

with `D` Euler differentiation. Here `F` is the nilpotent, `E` its conjugate transpose.
We prove this (`Dg`, `DX`) and the resulting leading-order equations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.ODE

open Set Filter Topology Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder Matrix.Norms.Operator
variable {n : Type} [Fintype n] [DecidableEq n]

section

lemma unit_inv {g : Mat n} (h : IsUnit g) : g⁻¹⁻¹ = g :=
  nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

lemma cancel {g : Mat n} (h : IsUnit g) :
    g⁻¹ * g = 1 ∧ g * g⁻¹ = 1 ∧ g⁻¹⁻¹ = g ∧
    (∀ x, g⁻¹ * (g*x) = x) ∧ (∀ x, g * (g⁻¹*x) = x) :=
  ⟨mat_inv_mul h, mat_mul_inv h, unit_inv h,
   fun x => by rw [←mul_assoc, mat_inv_mul h, one_mul],
   fun x => by rw [←mul_assoc, mat_mul_inv h, one_mul]⟩

lemma transport_lie (g k : Mat n) (h : k * g = 1) (x y : Mat n) :
    g * ⁅x, y⁆ * k = ⁅g * x * k, g * y * k⁆ := by
  have e (z : Mat n) : k * (g * z) = z := by rw [←mul_assoc, h, one_mul]
  simp [Ring.lie_def, mul_sub, sub_mul, mul_assoc, e]

lemma trace_lie (x y : Mat n) : (⁅x, y⁆).trace = 0 := by
  rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self]

lemma adj_lie (x y : Mat n) : ⁅x, y⁆ᴴ = ⁅yᴴ, xᴴ⁆ := by simp [Ring.lie_def]

lemma lie_mul (x y z : Mat n) : ⁅x, y*z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

end

section
variable {f f' : ℝ → Mat n}

omit [DecidableEq n] in
lemma Tidy.entry (hf : Tidy f) (i j : n) : Tidy (fun t => f t i j) :=
  hf.map (entryLinearMap ℂ ℂ i j)

lemma Tidy.matrix (hf : ∀ i j, Tidy (fun t => f t i j)) : Tidy f := by
  rw [funext (fun t => matrix_eq_sum_single (f t))]
  exact .sum fun i _ => .sum fun j _ => (hf i j).map (singleLinearMap ℂ i j)

lemma Euler.sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {s : Finset ι} {p q : ι → ℝ → E}
    (h : ∀ i ∈ s, Euler (p i) (q i)) :
    Euler (fun t => ∑ i ∈ s, p i t) (fun t => ∑ i ∈ s, q i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (0:E)
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma Euler.matrix (h : ∀ i j, Euler (fun t => f t i j) (fun t => f' t i j)) : Euler f f' := by
  rw [funext (fun t => matrix_eq_sum_single (f t)), funext (fun t => matrix_eq_sum_single (f' t))]
  exact .sum fun i _ => .sum fun j _ =>
    (h i j).map (singleLinearMap ℝ i j).toContinuousLinearMap

omit [DecidableEq n] in
lemma Euler.adj (h : Euler f f') : Euler (fun t => (f t)ᴴ) (fun t => (f' t)ᴴ) := by
  exact h.map (starL' ℝ (A := Mat n)).toContinuousLinearMap

end

/-- t to diagonal power pY. -/
def scale (w : n → ℤ) (p t : ℝ) : Mat n := diagonal fun i => mon (p*w i) t

namespace scale

variable (w : n → ℤ) {t : ℝ}

omit [Fintype n] in
lemma adj (p t : ℝ) : (scale w p t)ᴴ = scale w p t := by simp [scale]

omit [Fintype n] in
lemma zero (t : ℝ) : scale w 0 t = 1 := by simp [scale]

lemma add (ht : 0 < t) (p q : ℝ) :
    scale w (p+q) t = scale w p t * scale w q t := by simp [scale, add_mul, mon.add ht]

lemma neg (ht : 0 < t) (p : ℝ) : scale w (-p) t = (scale w p t)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [←add w ht, add_neg_cancel, zero])).symm

lemma unit (ht : 0 < t) (p : ℝ) : IsUnit (scale w p t) :=
  .of_mul_eq_one (scale w (-p) t) (by rw [←add w ht, add_neg_cancel, zero])

lemma det (ht : 0 < t) (p : ℝ) (hs : ∑ i, w i = 0) : (scale w p t).det = 1 := by
  have h (s : Finset n) : ∏ i ∈ s, mon (p*w i) t = mon (p * (∑ i ∈ s, w i : ℤ)) t := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Int.cast_add, mul_add, mon.add ht]
  rw [scale, det_diagonal, h, hs]; simp

lemma tidy (p : ℝ) : Tidy (scale w p) := by
  refine .matrix fun i j => ?_
  by_cases h:i=j
  · simpa [scale, h] using Tidy.power (p*w j)
  · simpa [scale, h] using Tidy.const (0:ℂ)

lemma euler (p : ℝ) :
    Euler (scale w p) (fun t => (p:ℂ) • (diagW w * scale w p t)) := by
  refine .matrix fun i j => ?_
  by_cases h:i=j
  · simpa [scale, diagW, h, mul_assoc] using Euler.power (p*w j)
  · simpa [scale, diagW, h] using Euler.const (0:ℂ)

lemma euler' (p : ℝ) :
    Euler (scale w p) (fun t => (p:ℂ) • (scale w p t * diagW w)) := by
  refine (euler w p).cong (.of_forall fun t => ?_)
  simp [diagW, scale, mul_comm]

lemma entry (ht : 0 < t) (p q : ℝ) (x : Mat n) (i j : n) :
    (scale w p t * x * scale w q t) i j = mon (p*w i + q*w j) t * x i j := by
  rw [scale, scale, mul_diagonal, diagonal_mul, mon.add ht, mul_right_comm]

lemma shift (ht : 0 < t) (p : ℝ) (k : ℤ) (x : Mat n)
    (h : ∀ i j, w i - w j ≠ k → x i j = 0) :
    scale w p t * x * scale w (-p) t = mon (p*k) t • x := by
  ext i j
  rw [entry w ht, Matrix.smul_apply, smul_eq_mul]
  by_cases he:w i - w j = k
  · rw [←he]; congr 2; push_cast; ring
  · rw [h i j he, mul_zero, mul_zero]

lemma down (ht : 0 < t) (p : ℝ) {F : Mat n} (h : StdNil w F) :
    scale w p t * F * scale w (-p) t = mon (-2*p) t • F := by
  rw [shift w ht p (-2) F (fun i j hij => h.1 _ _ (by omega))]
  norm_num [mul_comm]

lemma up (ht : 0 < t) (p : ℝ) {F : Mat n} (h : StdNil w F) :
    scale w (-p) t * Fᴴ * scale w p t = mon (-2*p) t • Fᴴ := by
  simpa only [conjTranspose_mul, adj, mul_assoc, conjTranspose_smul, mon.star] using
    congrArg Matrix.conjTranspose (down w ht p h)

end scale

lemma lie_diagW (w : n → ℤ) (x : Mat n) (i j : n) :
    ⁅diagW w, x⁆ i j = (w i - w j : ℂ) * x i j := by
  rw [Ring.lie_def, diagW, Matrix.sub_apply, diagonal_mul, mul_diagonal]; ring

omit [Fintype n] in
lemma adj_diagW (w : n → ℤ) : (diagW w)ᴴ = diagW w := by simp [diagW]

/-- Harmonic metric along one ray, in Jordan coordinates. -/
structure Harmonic (n : Type) [Fintype n] [DecidableEq n] where
  w : n → ℤ
  F : Mat n
  std : StdNil w F
  H : ℝ → Mat n
  T : ℝ → Mat n
  tidyH : Tidy H
  tidyT : Tidy T
  pos : ∀ᶠ t in atTop, (H t).PosDef
  det : ∃ c ≠ 0, ∀ᶠ t in atTop, ‖(H t).det‖ = c
  DH : Euler H (fun t => H t * T t)
  DT : Euler T (fun t => T t + mon 2 t • ⁅F, (H t)⁻¹ * Fᴴ * H t⁆)

namespace Harmonic

variable (h : Harmonic n)

def Y := diagW h.w

/-- Renormalized metric. p=1/2 gives symmetric normalization. -/
def g (p t : ℝ) :=
  scale h.w (-p) t * h.H t * scale h.w (-(1-p)) t

/-- Transported difference of logarithmic velocities. -/
def U (p t : ℝ) :=
  scale h.w (1-p) t * h.T t * scale h.w (-(1-p)) t - h.Y

def X (p t : ℝ) := h.g p t * h.U p t

lemma unit (p : ℝ) : ∀ᶠ t in atTop, IsUnit (h.g p t) := by
  filter_upwards [eventually_gt_atTop 0, h.pos] with t ht hp
  exact ((scale.unit _ ht _).mul hp.isUnit).mul (scale.unit _ ht _)

lemma g_tidy (p : ℝ) : Tidy (h.g p) :=
  ((scale.tidy _ _).mul h.tidyH).mul (scale.tidy _ _)

lemma X_tidy (p : ℝ) : Tidy (h.X p) :=
  (h.g_tidy p).mul ((((scale.tidy _ _).mul h.tidyT).mul (scale.tidy _ _)).sub (.const _))

lemma Dg (p : ℝ) : Euler (h.g p) (fun t => h.X p t - (p:ℂ) • ⁅h.Y, h.g p t⁆) := by
  apply (((scale.euler h.w (-p)).mul h.DH).mul (scale.euler' h.w (-(1-p)))).cong
  filter_upwards [eventually_gt_atTop 0] with t ht
  unfold X U Y g
  rw [Ring.lie_def, mul_sub, scale.neg h.w ht (1-p)]
  simp only [add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, cancel (scale.unit h.w ht (1-p))]
  push_cast
  module

/-- Transport adjoint. -/
lemma transport_adj {t : ℝ} (ht : 0 < t) (p : ℝ) (M : Mat n) :
    scale h.w (1-p) t * ((h.H t)⁻¹ * M * h.H t) * scale h.w (-(1-p)) t =
    (h.g p t)⁻¹ * (scale h.w (-p) t * M * scale h.w p t) * h.g p t := by
  rw [g, scale.neg h.w ht, scale.neg h.w ht]
  simp only [Matrix.mul_inv_rev, mul_assoc, cancel (scale.unit h.w ht p), cancel (scale.unit h.w ht (1-p))]

lemma transport_force {t : ℝ} (ht : 0 < t) (p : ℝ) :
    scale h.w (1-p) t * (mon 2 t • ⁅h.F, (h.H t)⁻¹ * h.Fᴴ * h.H t⁆) * scale h.w (-(1-p)) t =
    ⁅h.F, (h.g p t)⁻¹ * h.Fᴴ * h.g p t⁆ := by
  rw [mul_smul_comm, smul_mul_assoc,
    transport_lie _ _ (by rw [← scale.add h.w ht, neg_add_cancel, scale.zero]),
    scale.down h.w ht _ h.std, h.transport_adj ht, scale.up h.w ht _ h.std,
    mul_smul_comm, smul_mul_assoc, smul_lie, lie_smul]
  rw [smul_smul, smul_smul, ←mon.add ht, ←mon.add ht,
    show 2+-2*(1-p)+-2*p = 0 by ring, mon.zero, one_smul]

lemma force_split (g : Mat n) (hu : IsUnit g) :
    ⁅h.F, g⁻¹ * h.Fᴴ * g⁆ =
    ⁅h.F, g⁻¹ * ⁅h.Fᴴ, g⁆⁆ - h.Y := by
  have e : ⁅h.F, h.Fᴴ⁆ = -h.Y := by rw [Ring.lie_def, Y, ←h.std.2]; abel
  rw [Ring.lie_def h.Fᴴ, mul_sub, ←mul_assoc, ←mul_assoc, mat_inv_mul hu, one_mul, lie_sub, e]
  abel

lemma DU (p : ℝ) : Euler (h.U p) (fun t =>
    h.U p t + (1-(p:ℂ)) • ⁅h.Y, h.U p t⁆ + ⁅h.F, (h.g p t)⁻¹ * ⁅h.Fᴴ, h.g p t⁆⁆) := by
  apply ((((scale.euler h.w (1-p)).mul h.DT).mul
    (scale.euler' h.w (-(1-p)))).sub_const h.Y).cong
  filter_upwards [eventually_gt_atTop 0, h.unit p] with t ht hu
  rw [mul_add, add_mul, add_mul, h.transport_force ht, h.force_split _ hu,
    U, lie_sub, lie_self, sub_zero, Ring.lie_def h.Y]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, Y]
  push_cast
  module

lemma force_mul (g : Mat n) (hu : IsUnit g) (F v : Mat n) :
    g * ⁅F, g⁻¹*v⁆ = ⁅F, v⁆ + ⁅g, F⁆ * g⁻¹ * v := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, cancel hu, one_mul]
  abel

/-- Quadratic terms on RHS of comparison equation. -/
def quad (g x : Mat n) :=
  (x - ⁅h.Y, g⁆) * g⁻¹ * x + ⁅g, h.F⁆ * g⁻¹ * ⁅h.Fᴴ, g⁆

lemma DX (p : ℝ) : Euler (h.X p) (fun t =>
    h.X p t + (1-(p:ℂ)) • ⁅h.Y, h.X p t⁆ + ⁅h.F, ⁅h.Fᴴ, h.g p t⁆⁆ +
      h.quad (h.g p t) (h.X p t)) := by
  apply ((h.Dg p).mul (h.DU p)).cong
  filter_upwards [h.unit p] with t hu
  rw [mul_add, force_mul _ hu]
  simp only [X, quad, lie_mul, mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, cancel hu]
  module

end Harmonic

section

variable {α : Type*} {l : Filter α} {f : α → Mat n} {x : Mat n}

omit [Fintype n] [DecidableEq n] in
lemma lim_adj (hf : Tendsto f l (𝓝 x)) : Tendsto (fun t => (f t)ᴴ) l (𝓝 xᴴ) := hf.star

lemma lim_inv (hf : Tendsto f l (𝓝 x)) (hu : IsUnit x) :
    Tendsto (fun t => (f t)⁻¹) l (𝓝 x⁻¹) :=
  (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero)).tendsto.comp hf

lemma lim_det (hf : Tendsto f l (𝓝 x)) : Tendsto (fun t => (f t).det) l (𝓝 x.det) :=
  (continuous_id'.matrix_det.tendsto x).comp hf

end

namespace Growth

variable {f : ℝ → Mat n} {d : ℝ} {x : Mat n}

lemma left_mul (hf : Growth d f x) (y : Mat n) :
    Growth d (fun t => y * f t) (y*x) := by simpa using (const y).mul hf

lemma right_mul (hf : Growth d f x) (y : Mat n) :
    Growth d (fun t => f t * y) (x*y) := by simpa using hf.mul (const y)

lemma left (hf : Growth d f x) (y : Mat n) :
    Growth d (fun t => ⁅y, f t⁆) ⁅y, x⁆ :=
  (hf.left_mul y).sub (hf.right_mul y)

lemma right (hf : Growth d f x) (y : Mat n) :
    Growth d (fun t => ⁅f t, y⁆) ⁅x, y⁆ :=
  (hf.right_mul y).sub (hf.left_mul y)

omit [DecidableEq n] in
lemma adj (hf : Growth d f x) :
    Growth d (fun t => (f t)ᴴ) xᴴ := by
  simpa only [Growth, conjTranspose_smul, mon.star] using! lim_adj hf.tendsto

end Growth

namespace Harmonic

variable (h : Harmonic n)

/-- Static solution. We include the degenerate static zero. -/
structure Static (c : Mat n) : Prop where
  Y : ⁅h.Y, c⁆ = 0
  E : ⁅h.Fᴴ, c⁆ = 0
  F : ⁅c, h.F⁆ = 0

lemma static_zero : h.Static 0 := ⟨by simp, by simp, by simp⟩

def grad (p d : ℝ) (v : Mat n) :=
  (d:ℂ) • v + (p:ℂ) • ⁅h.Y, v⁆

def residual (p d : ℝ) (v : Mat n) :=
  (d:ℂ) • h.grad p d v -
    (h.grad p d v + (1-(p:ℂ)) • ⁅h.Y, h.grad p d v⁆ + ⁅h.F, ⁅h.Fᴴ, v⁆⁆)

variable {p d : ℝ} {c v : Mat n}

lemma grow_X (hc : h.Static c) (hg : Growth d (fun t => h.g p t - c) v) :
    Growth d (h.X p) (h.grad p d v) := by
  have hd := ((h.g_tidy p).sub (.const c)).euler hg ((h.Dg p).sub_const c)
  simpa [grad, lie_sub, hc.Y] using hd.add ((hg.left h.Y).const_smul p)

/-- Leading-order equation. -/
lemma grow_quad (hc : h.Static c) (hg : Growth d (fun t => h.g p t - c) v) :
    Growth d (fun t => h.quad (h.g p t) (h.X p t)) (h.residual p d v) := by
  have hx := h.grow_X hc hg
  have hd := (h.X_tidy p).euler hx (h.DX p)
  simpa [residual, lie_sub, hc.E] using hd.sub ((hx.add ((hx.left h.Y).const_smul
    (1-(p:ℂ)))).add ((hg.left h.Fᴴ).left h.F))

lemma grow_X' (hg : Growth d (h.g p) v) : Growth d (h.X p) (h.grad p d v) :=
  h.grow_X h.static_zero (by simpa)

lemma grow_quad' (hg : Growth d (h.g p) v) :
    Growth d (fun t => h.quad (h.g p t) (h.X p t)) (h.residual p d v) :=
  h.grow_quad h.static_zero (by simpa)

lemma lim_unit (hg : Tendsto (h.g p) atTop (𝓝 v)) : IsUnit v := by
  obtain ⟨a, ha, he⟩ := h.det
  have e : ‖v.det‖ = a := tendsto_nhds_unique (lim_det hg).norm
    (tendsto_const_nhds.congr' (by
      filter_upwards [he, eventually_gt_atTop 0] with t he ht
      simp [g, scale.det _ ht _ h.std.sum, he]))
  rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ←norm_ne_zero_iff, e]

lemma lim_eq (hg : Growth 0 (h.g p) v) :
    h.residual p 0 v = h.quad v (h.grad p 0 v) := by
  have hi := Growth.at_zero.mpr (lim_inv hg.lim (h.lim_unit hg.lim))
  have hx := h.grow_X' hg
  refine (h.grow_quad' hg).unique ?_
  simpa [quad] using (((hx.sub (hg.left h.Y)).mul hi).mul hx).add
    (((hg.right h.F).mul hi).mul (hg.left h.Fᴴ))

lemma linearized (hc : h.Static c) (hd : d < 0) (hg : Growth d (fun t => h.g p t - c) v) :
    h.residual p d v = 0 := by
  have hl : Tendsto (h.g p) atTop (𝓝 c) := by
    simpa using! (hg.weaken hd).lim.add_const c
  have hi := Growth.at_zero.mpr (lim_inv hl (h.lim_unit hl))
  have hx := h.grow_X hc hg
  refine (h.grow_quad hc hg).unique ?_
  simpa [quad, lie_sub, sub_lie, hc.Y, hc.E, hc.F] using
    ((((hx.sub (hg.left h.Y)).mul hi).mul hx).add
      (((hg.right h.F).mul hi).mul (hg.left h.Fᴴ))).weaken (b := d) (by linarith)

lemma adj_g (p : ℝ) : ∀ᶠ t in atTop, (h.g p t)ᴴ = h.g (1-p) t := by
  filter_upwards [h.pos] with t ht
  simp [g, scale.adj, ht.isHermitian.eq, mul_assoc]

lemma g_zero (t : ℝ) : h.g 0 t = h.H t * scale h.w (-1) t := by simp [g, scale.zero]

lemma g_one (t : ℝ) : h.g 1 t = scale h.w (-1) t * h.H t := by simp [g, scale.zero]

lemma center_pos : ∀ᶠ t in atTop, (h.g (1/2) t).PosDef := by
  filter_upwards [h.pos, eventually_gt_atTop 0] with t hp ht
  have hu := scale.unit h.w ht (-(1/2))
  rw [g, show (1:ℝ)-1/2 = 1/2 by norm_num]
  simpa [scale.adj] using hp.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)

lemma adj_Y : h.Yᴴ = h.Y := adj_diagW _

lemma adj_X : ∀ᶠ t in atTop, (h.X (1/2) t)ᴴ = h.X (1/2) t - ⁅h.Y, h.g (1/2) t⁆ := by
  have hd := h.Dg (1/2)
  have e := (hd.adj.congr (by
    filter_upwards [h.center_pos] with t ht using ht.isHermitian.eq)).unique hd
  filter_upwards [e, h.center_pos] with t he ht
  rw [conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    adj_lie, h.adj_Y, ht.isHermitian.eq, ←lie_skew _ h.Y] at he
  rw [sub_eq_iff_eq_add.mp he]
  push_cast
  module

lemma Static.entry {h : Harmonic n} (hc : h.Static c) {i j} (hne : h.w i ≠ h.w j) :
    c i j = 0 := by
  have ht : (h.w i : ℂ) ≠ h.w j := by exact_mod_cast hne
  have e := congrArg (fun x : Mat n => x i j) hc.Y
  simpa [Harmonic.Y, lie_diagW, sub_ne_zero.mpr ht] using e

lemma shift (hc : h.Static c) (p q : ℝ) (i j : n) :
    ∀ᶠ t in atTop, (h.g p t - c) i j =
      mon ((q-p)*(h.w i - h.w j)) t * (h.g q t - c) i j := by
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Matrix.sub_apply, Matrix.sub_apply, g, g, scale.entry _ ht, scale.entry _ ht,
    mul_sub, ←mul_assoc, ←mon.add ht]
  congr 1
  · congr 2; ring
  · by_cases he:h.w i = h.w j
    · simp [he]
    · simp [hc.entry he]

lemma trace_grad (p d : ℝ) (v : Mat n) :
    (h.grad p d v).trace = d * v.trace := by simp [grad, trace_lie]

lemma trace_residual (p d : ℝ) (v : Mat n) :
    (h.residual p d v).trace = (d-1) * d * v.trace := by
  simp [residual, trace_lie, h.trace_grad]
  ring

end Harmonic
end OAI.NumberTheory.Transcendence.MumfordTate.Spec.ODE
