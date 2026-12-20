module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Boxes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

/-- Share threshold and accuracy. -/
structure Knife where
  t : ℝ
  eta : ℝ
  pos : 0 < eta
  left : eta < t
  right : t + eta < 1

namespace Knife

open Real Filter Stage

variable (d : Knife)

/-- Exponential grid bin. -/
def g (k : ℤ) := exp (k*(d.eta/8))

lemma g_pos (k) : 0 < d.g k := exp_pos _

lemma g_mono : StrictMono d.g :=
  fun _ _ h => exp_lt_exp.mpr (by cash [d.pos])

lemma g_step (k) : d.g k ≤ d.g (k+1) := d.g_mono.monotone (by omega)

lemma g_upper (k) : d.g (k+1) ≤ d.g k + d.eta/4 * d.g k := by
  have e : exp (d.eta/8) ≤ 1 + d.eta/4 := by
    have e := add_one_le_exp (-(d.eta/8))
    rw [exp_neg] at e
    cash [d.pos,d.left,d.right,exp_pos (d.eta/8)]
  unfold g
  rw [Int.cast_add,Int.cast_one,add_mul,one_mul,exp_add]
  cash [exp_pos ((k:ℝ)*(d.eta/8))]

/-- Output slope threshold. -/
def threshold (k j : ℤ) := d.t * d.g k - (1-d.t) * d.g j

def lo (r : ℝ) := (d.t-d.eta)*r
def hi (r : ℝ) := (d.t+d.eta)*r

variable {a b r : ℝ}

lemma lo_pos (hr : 0 < r) : 0 < d.lo r := by unfold lo; cash [d.left]

lemma sep (hr : 0 < r) : d.lo r < d.hi r := by unfold lo hi; cash [d.pos]

lemma hi_pos (hr : 0 < r) : 0 < d.hi r := (d.lo_pos hr).trans (d.sep hr)

lemma room (hr : 0 < r) : d.hi r < r := by unfold hi; cash [d.right]

lemma threshold_lt (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=r)
    (h : d.hi r ≤ a) (k j) :
    d.threshold k j * r < d.g k * a + -d.g (j+1) * b := by
  subst r
  unfold hi at h
  unfold threshold
  cash [d.g_upper j,d.g_pos k,d.g_pos j,d.pos,d.eta*d.g k,d.eta*d.g j]

lemma threshold_gt (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=r)
    (h : a ≤ d.lo r) (k j) :
    -(-d.g (k+1) * a + d.g j * b) < d.threshold k j * r := by
  subst r
  unfold lo at h
  unfold threshold
  cash [d.g_upper k,d.g_pos k,d.g_pos j,d.pos,d.eta*d.g k,d.eta*d.g j]

def north := (Line.base spindle).turn
def south (u : Bool) := (north u).away
def line (u : Bool) := (north u).meet

@[simp] lemma axis_north (u) : (north u).axis = spindle := by simp [north]
@[simp] lemma axis_south (u v) : (south u v).axis = spindle := by simp [south]
@[simp] lemma axis_line (u v) : (line u v).axis = spindle := by simp [line]

def board (N : ℕ) := Finset.Ico (-(N:ℤ)) (N:ℤ)

lemma board_mono : Monotone board :=
  fun _ _ h => Finset.Ico_subset_Ico (by omega) (by omega)

variable {K : Type} [Field K]

section
variable (R : Stage K)

def partX (u v : Bool) (k : ℤ) (x : R.A) :=
  R.box (line u v) (d.g k) (d.g (k+1)) (R.high (north u) 0 x)

def partY (u v : Bool) (j : ℤ) (y : R.A) :=
  R.box (-line u v) (d.g j) (d.g (j+1)) (R.high (south u v) 0 y)

def gate (u v : Bool) (k j : ℤ) (x y : R.A) :=
  R.high (line u v) (d.threshold k j) (x*y)

def geo (N : ℕ) (x y : R.A) :=
  ∑ u, ∑ v, ∑ k ∈ board N, ∑ j ∈ board N,
    d.gate R u v k j (d.partX R u v k x) (d.partY R u v j y)

lemma partX_blade (u v k) : R.Blade (d.partX R u v k) :=
  (blade_box (axis_line u v) _ _).comp (.high (axis_north u) _)

lemma partY_blade (u v j) : R.Blade (d.partY R u v j) :=
  (blade_box (l := -line u v) (by simp) _ _).comp (.high (axis_south u v) _)

lemma gate_form (u v k j) : R.Form (d.gate R u v k j) :=
  Form.mul.post (.high (axis_line _ _) _)


lemma geo_form (N) : R.Form (d.geo R N) :=
  Form.sum (fun _ => Form.sum (fun _ => Form.sum (fun _ => Form.sum (fun _ =>
    (d.gate_form ..).pre (d.partX_blade ..) (d.partY_blade ..)) _) _) _) _

end

variable {R : Stage K}

/-- Bilinear kernel. On a single output slice we use horizontal
overrides outside a buffer (in horizontal coordinate of the first
argument). Inside the buffer we scan finite slope boxes. -/
def select (N : ℕ) (p : R.Point) (x y : R.A) :=
  p.e (
    R.above (d.hi p.r) x * y
    + d.geo R N (R.above (d.lo p.r) x - R.above (d.hi p.r) x) y)

variable (N : ℕ) (p : R.Point) {x : R.A}

lemma form : R.Form (d.select N p) := by
  have l := Blade.above (R := R) (d.lo_pos p.pos).ne'
  have h := Blade.above (R := R) (d.hi_pos p.pos).ne'
  exact ((Form.mul.pre h .id).plus ((d.geo_form R N).pre (l.minus h) .id)).post (.slice p.i)

lemma rate (x y) : R.Rate p.r (d.select N p x y) := p.loc _

lemma top (h : R.Gt (d.hi p.r) x) (y : R.A) : d.select N p x y = p.e (x*y) := by
  have l := (h.ge (d.hi_pos p.pos).ne').gt (d.sep p.pos)
  rw [select,l.above_eq (d.lo_pos p.pos).ne',h.above_eq (d.hi_pos p.pos).ne', sub_self,
    (d.geo_form R N).zero1,add_zero]


lemma bottom (h : R.Lt (d.lo p.r) x) (y : R.A) : d.select N p x y = 0 := by
  have g := (h.le (d.lo_pos p.pos).ne').lt (d.sep p.pos)
  rw [select,h.above_zero (d.lo_pos p.pos).ne',g.above_zero (d.hi_pos p.pos).ne', sub_self,
    (d.geo_form R N).zero1,zero_mul,add_zero,map_zero]

lemma middle (l : R.Gt (d.lo p.r) x) (h : R.Lt (d.hi p.r) x) (y : R.A) :
    d.select N p x y = p.e (d.geo R N x y) := by
  rw [select,l.above_eq (d.lo_pos p.pos).ne',h.above_zero (d.hi_pos p.pos).ne',sub_zero,
    zero_mul,zero_add]

lemma raw (hx : R.Rate a x) (h : d.hi p.r < a) (y) : d.select N p x y = p.e (x*y) :=
  d.top N p (hx.ge.gt h) y

lemma zero (hx : R.Rate a x) (h : a < d.lo p.r) (y) : d.select N p x y = 0 :=
  d.bottom N p (hx.le.lt h) y

private lemma side {i : R.I} {c : ℝ} (hi : R.At i a) (hc : c ≠ 0) (z : R.A) :
    (a ≤ c ∧ R.Lt c (R.slice i z)) ∨ (c ≤ a ∧ R.Gt c (R.slice i z)) := by
  rcases lt_trichotomy a c with h|rfl|h
  · exact .inl ⟨h.le,(hi.le z).lt h⟩
  · exact (R.decides i a hc).imp
      (fun g => ⟨le_rfl,fun _ => (g z).eq⟩) (fun g => ⟨le_rfl,fun _ => (g z).eq⟩)
  · exact .inr ⟨h.le,(hi.ge z).gt h⟩

lemma cases_slice {i : R.I} (hi : R.At i a) (x y) :
    (d.hi p.r ≤ a ∧ d.select N p (R.slice i x) y = p.e (R.slice i x * y)) ∨
    (a ≤ d.lo p.r ∧ d.select N p (R.slice i x) y = 0) ∨
    (d.lo p.r ≤ a ∧ a ≤ d.hi p.r ∧
      d.select N p (R.slice i x) y = p.e (d.geo R N (R.slice i x) y)) := by
  rcases side hi (d.lo_pos p.pos).ne' x with ⟨ha,h⟩|⟨ha,h⟩
  · exact .inr (.inl ⟨ha,d.bottom N p h y⟩)
  rcases side hi (d.hi_pos p.pos).ne' x with ⟨ha',g⟩|⟨ha',g⟩
  · exact .inr (.inr ⟨ha,ha',d.middle N p h g y⟩)
  · exact .inl ⟨ha',d.top N p g y⟩

lemma double {x y : R.A} (hx : R.Pos x) (hy : R.Pos y) :
    R.Double p.r (fun i j => d.select N p (R.slice i x) (R.slice j y))
      (d.select N p x y) :=
  (d.form N p).double (d.rate N p) hx hy

lemma unit (hx : R.Pos x) : d.select N p x 1 = p.e x := by
  apply Eq.trans (b := p.e (x*1)) _ (by rw [mul_one])
  refine (d.double N p hx R.rate_one.ge).eq_of
    ((Form.mul.post (.slice p.i)).double (fun _ _ => p.loc _) hx R.rate_one.ge) ?_
  intro i j a b h
  change d.select _ _ _ _ = p.e (R.slice i x * R.slice j 1)
  by_cases hz : R.slice j 1 = 0
  · rw [hz,(d.form N p).zero2,mul_zero,map_zero]
  · have e := (h.right 1).unique (R.rate_one.slice j) hz
    exact d.raw N p (h.left x) (by cash [h.eq,d.room p.pos]) _

/-- Realization property. -/
def Cuts (x y z : R.A) :=
  ∀ᶠ n in atTop, ∀ p : R.Point, p.e z = d.select n p x y

end Knife
end OAI.NumberTheory.RankCircuits.Sharp
