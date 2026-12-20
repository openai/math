module

public import OAI.NumberTheory.RankCircuits.Assembly.Layout

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology


open Window MeasureTheory

namespace Strip

variable (q : Strip) (d : Recipe)

/-- Main-register unit and radius after factoring ε. -/
def δ := 1 / (d.N * √q.s)

def D := q.b * q.δ d

def ramp (j : ℕ) := (2 * j * q.C / d.N) * q.δ d

theorem δ_pos : 0 < q.δ d := by cash [q.s_pos,d.casts] unfold [δ]

theorem D_pos : 0 < q.D d := by cash [q.bank_one,q.δ_pos d] unfold [D]

/-- Angular label. Arguments: lane sign i, jitter scalar u,
log frequency x, normalized velocity v. -/
def paint (i u x v : ℝ) :=
  let V := exp ((q.x-x)/2)*v
  q.δ d * (-(q.σ*i)*Window.clip q.C V - d.η*u*Window.clip (q.C/d.η) V)

theorem paint_abs (i u x v : ℝ) :
    |q.paint d i u x v| ≤ q.δ d * (q.C * (|i|+|u|)) := by
  let V := exp ((q.x-x)/2)*v
  have hη := d.jitter
  have h := clip_le_left q.C V
  have h' := clip_le_left (q.C/d.η) V
  dsimp only [paint]
  rw [abs_mul, abs_of_pos (q.δ_pos d)]
  apply mul_le_mul_of_nonneg_left _ (q.δ_pos d).le
  change |-(q.σ*i)*Window.clip q.C V - d.η*u*Window.clip (q.C/d.η) V| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_neg,abs_mul,abs_mul,abs_mul]
  rw [abs_of_pos hη,show |q.σ| = 1 by cash [q.sign], one_mul]
  rw [abs_of_pos q.clip] at h
  rw [abs_of_pos (by cash [q.clip] : 0 < q.C/d.η)] at h'
  have hh := (le_div_iff₀ hη).mp h'
  linear_combination |i| *h + |u| *hh

@[fun_prop] theorem continuous_paint (i u x : ℝ) :
    Continuous (q.paint d i u x) := by unfold paint; fun_prop

theorem paint_zero (i u x : ℝ) :
    ∫ v, q.paint d i u x v ∂gauss = 0 := by
  have h (v : ℝ) : q.paint d i u x (-v) = -q.paint d i u x v := by
    simp only [paint,mul_neg,clip_neg]; ring
  have p := int_map gauss_neg (q.paint d i u x) (q.continuous_paint d i u x).aestronglyMeasurable
  simp_rw [h,integral_neg] at p
  linarith

theorem exp_transfer (x : ℝ) :
    q.δ d * exp ((q.x-x)/2) = exp (-x/2) / d.N := by
  simp only [δ,s,← exp_half]
  rw [show (q.x-x)/2=q.x/2 + -x/2 by ring,exp_add]
  have hN : 0 < (d.N : ℝ) := by cash [d.casts]
  field_simp

private theorem clip_norm (x : ℝ) :
    exp ((q.x-x)/2) * q.clipAt x = q.C := by
  rw [clipAt,mul_left_comm,← exp_add,show (q.x-x)/2 + (x-q.x)/2=0 by ring,exp_zero,mul_one]

theorem paint_band (i u x v : ℝ) :
    q.paint d i u x v = exp (-x/2)/d.N *
      (-(q.σ*i)*Window.clip (q.clipAt x) v -
        d.η*u*Window.clip (q.clipAt x/d.η) v) := by
  have a := clip_scale (exp_pos ((q.x-x)/2)).le
  have h := a (q.clipAt x) v
  have j := a (q.clipAt x/d.η) v
  rw [clip_norm] at h
  rw [← mul_div_assoc,clip_norm] at j
  simp only [paint,h,j,← q.exp_transfer d x]
  ring

theorem D_band (x : ℝ) :
    q.D d = exp (-x/2)/d.N * q.bankAt x := by
  rw [D,← q.exp_transfer d x,bankAt,mul_assoc,
    mul_left_comm (exp ((q.x-x)/2)), ← exp_add,
    show (q.x-x)/2+(x-q.x)/2=0 by ring,exp_zero]
  ring

private def P₀ (r : Strip) (h x y v w : ℝ) :=
  q.D d * r.D d + q.paint d 1 0 x v * r.paint d h 0 y w +
    (q.paint d 0 1 x v * r.paint d 0 1 y w)/3

private lemma pair₀ (r : Strip) (h x y v w : ℝ) :
    q.P₀ d r h x y v w =
      exp (-x/2) / d.N * (exp (-y/2) / d.N) *
      (q.bankAt x * r.bankAt y +
       (q.σ * r.σ * h) *
        (Window.clip (q.clipAt x) v * Window.clip (r.clipAt y) w) +
       d.η^2/3 *
        (Window.clip (q.clipAt x/d.η) v * Window.clip (r.clipAt y/d.η) w)) := by
  unfold P₀
  rw [q.D_band d x,r.D_band d y]
  simp only [paint_band]
  ring

private def factor (r : Strip) (p : PPIdx) (y : ℝ) :=
  q.m*q.s * (r.m*r.s) * (logp p.1 * exp (-y))

private lemma pair_pay (r : Strip) (h x y : ℝ) (p : PPIdx)
    (hxy : y = x + shift p) (v w : ℝ) :
    q.factor r p y * q.P₀ d r h x y v w =
      Window.weight p / d.N^2 * q.pay r d (q.σ*r.σ*h) x y v w := by
  rw [pair₀,pay,← mul_assoc,← mul_assoc (Window.weight p / _)]
  congr 1
  simp only [factor,s,Window.weight,f, div_eq_mul_inv,← mul_assoc]
  have e : exp q.x * exp r.x * exp (-y) * exp (-x * 2⁻¹) * exp (-y * 2⁻¹) =
      exp (-shift p * 2⁻¹) * exp (q.x-x) * exp (r.x-y) := by
    simp only [← exp_add,hxy]; congr 1; ring
  rw [← inv_pow]
  linear_combination q.m * r.m * logp p.1 * ((d.N : ℝ)⁻¹)^2 * e

private lemma paint_linear (i u x v : ℝ) :
    q.paint d i u x v = i * q.paint d 1 0 x v + u * q.paint d 0 1 x v := by
  unfold paint
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V W : Ω → ℝ}

lemma paint_prod_int (r : Strip) (i u i' u' x y : ℝ)
    (hv : Measurable V) (hw : Measurable W) :
    Integrable (fun z => q.paint d i u x (V z) * r.paint d i' u' y (W z)) μ := by
  have h :=
    ((q.continuous_paint d i u x).measurable.comp hv).mul
      ((r.continuous_paint d i' u' y).measurable.comp hw)
  apply intable_c
  · exact h.aestronglyMeasurable
  · intro z
    rw [abs_mul]
    exact mul_le_mul (q.paint_abs ..) (r.paint_abs ..) (abs_nonneg _)
      (by cash [q.δ_pos d,q.clip])

/-- Payoff coefficient at a sector. After packing lane coordinates,
the terms with coefficients A,B have zero mean. -/
theorem polar_paint (r : Strip) (p : PPIdx) (h x y : ℝ)
    (hxy : y = x + shift p) (hv : Measurable V) (hw : Measurable W) :
    ∃ A B : ℝ, ∀ i u : ℝ, i = 1 ∨ i = -1 →
      q.m*q.s * (r.m*r.s) * (logp p.1 * exp (-y)) *
      (q.D d * r.D d +
        ∫ z, q.paint d i u x (V z) * r.paint d (h*i) u y (W z) ∂μ) =
      Window.weight p / d.N^2 *
        (∫ z, q.pay r d (q.σ*r.σ*h) x y (V z) (W z) ∂μ) +
      i*u * A + (u^2 - 1/3)*B := by
  let D := q.D d * r.D d
  let F := q.factor r p y
  let g (i u i' u' : ℝ) (z : Ω) :=
    q.paint d i u x (V z) * r.paint d i' u' y (W z)
  have hg (i u i' u') : Integrable (g i u i' u') μ :=
    q.paint_prod_int d r i u i' u' x y hv hw
  let P z := D + g 1 0 h 0 z + g 0 1 0 1 z/3
  let Y z := g 0 1 0 1 z
  let X z := g 1 0 0 1 z + g 0 1 h 0 z
  have hP : Integrable P μ := ((integrable_const _).add (hg ..)).add ((hg ..).div_const _)
  have hY : Integrable Y μ := hg ..
  have hX : Integrable X μ := (hg ..).add (hg ..)

  refine ⟨F * ∫ z, X z ∂μ, F * ∫ z, Y z ∂μ, ?_⟩
  intro i u hi
  have ep :
      Window.weight p / d.N^2 *
        (∫ z, q.pay r d (q.σ*r.σ*h) x y (V z) (W z) ∂μ) =
      F * ∫ z, P z ∂μ := by
    rw [← integral_const_mul,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => (q.pair_pay d r h x y p hxy ..).symm)
  have eg z :
      D + g i u (h*i) u z = P z + i*u * X z + (u^2 - 1/3)*Y z := by
    have e (v : ℝ) :
        r.paint d (h*i) u y v = i * r.paint d h 0 y v + u * r.paint d 0 1 y v := by
      unfold paint
      ring
    unfold P X Y g
    rw [q.paint_linear d i u,e]
    rcases hi with rfl|rfl <;> ring
  have ec : D + ∫ z, g i u (h*i) u z ∂μ =
      (∫ z, P z ∂μ) + i*u * (∫ z, X z ∂μ) + (u^2 - 1/3)*(∫ z, Y z ∂μ) := by
    have e := integral_congr_ae (μ:=μ) (Eventually.of_forall eg)
    rwa [integral_add (integrable_const _) (hg ..), integral_const, probReal_univ,one_smul,
      integral_add (show Integrable (fun z => P z + i*u*X z) μ from hP.add (hX.const_mul _)) (hY.const_mul _),
      integral_add hP (hX.const_mul _), integral_const_mul, integral_const_mul] at e
  rw [ep]
  change F * (D + ∫ z, g i u (h*i) u z ∂μ) = _
  rw [ec]; ring
