module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Layout

/-!
# Affine barrier geometry

Each spot carries one tangent per stencil point. We can piggyback
angular (and normal, for K4) guards on top of radial guards:
still convex and subadditive, and still paid from the radial guards
in the correct sector. Conversely when the guard surcharge is not
already large it pins us down very tightly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set

namespace Stencil

variable {J : Job} (P : Stencil J)

/-- Tangent calibrated at `x=q*i`. -/
def line (s : Spot) (i : P.points) (x : ℝ) : ℝ :=
  P.L * i.val * (2*x - s.q*i.val)

/-- Radial guard surcharge. -/
def dev (s : Spot) (i : P.points) (x : ℝ) : ℝ :=
  max 0 (|x - s.q*i.val| - s.q*P.d)

/-- Three-axis guard surcharge. -/
def guard (g : ℝ) (s : Spot) (i : P.points) (x w z : ℝ) : ℝ :=
  max (P.dev s i x)
   (max (|w - s.q*s.c*i.val| - s.q*i.val*g - s.q*P.d)
     (|z| - s.q*i.val - s.q*P.d))

/-- Full barrier for the slot. `p` will range between 0 and M;
`g` is the allowed angular spread. -/
def bar (g p : ℝ) (s : Spot) (i : P.points) (x w z : ℝ) : ℝ :=
  P.line s i x + p * P.guard g s i x w z

/-- Corresponding radial barrier for inputs. -/
def ray (s : Spot) (i : P.points) (x : ℝ) : ℝ :=
  P.line s i x + P.M * P.dev s i x


lemma dev_nn (s i x) : 0 ≤ P.dev s i x := le_max_left ..
lemma dev_le (g s i x w z) : P.dev s i x ≤ P.guard g s i x w z := le_max_left ..
lemma guard_nn (g s i x w z) : 0 ≤ P.guard g s i x w z :=
  (P.dev_nn ..).trans (P.dev_le ..)

lemma line_bar (g p s i x w z) (hp : 0 ≤ p) :
    P.line s i x ≤ P.bar g p s i x w z :=
  le_add_of_nonneg_right (mul_nonneg hp (P.guard_nn ..))

lemma line_ray (s i x) : P.line s i x ≤ P.ray s i x :=
  le_add_of_nonneg_right (mul_nonneg P.Mpos.le (P.dev_nn ..))

lemma ray_bar (g s i x w z) : P.ray s i x ≤ P.bar g P.M s i x w z :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.dev_le ..) P.Mpos.le)

lemma bar_zero (g s i x w z) : P.bar g 0 s i x w z = P.line s i x := by simp [bar]

variable {g p : ℝ} {s t u : Spot} {x w z : ℝ}

lemma guard_le (i : P.points) (b : ℝ) :
    P.guard g s i x w z ≤ b ↔
      (0 ≤ b ∧ |x-s.q*i.val| - s.q*P.d ≤ b) ∧
      |w-s.q*s.c*i.val| - s.q*i.val*g - s.q*P.d ≤ b ∧
      |z| - s.q*i.val - s.q*P.d ≤ b := by
  simp only [guard,dev,max_le_iff]

lemma line_add (h : s.Adds t u) (i : P.points) (x y : ℝ) :
    P.line u i (x+y) = P.line s i x + P.line t i y := by
  unfold line; rw [h.radial]; ring

lemma guard_add (h : s.Adds t u) (g) (i : P.points) (x w z x' w' z' : ℝ) :
    P.guard g u i (x+x') (w+w') (z+z') ≤ P.guard g s i x w z + P.guard g t i x' w' z' := by
  obtain ⟨⟨a,b⟩,c,d⟩ := (P.guard_le ..).mp (le_refl (P.guard g s i x w z))
  obtain ⟨⟨a',b'⟩,c',d'⟩ := (P.guard_le ..).mp (le_refl (P.guard g t i x' w' z'))
  rw [P.guard_le,h.angular,h.radial]
  refine ⟨⟨add_nonneg a a',?_⟩,?_,?_⟩
  · rw [add_mul,add_sub_add_comm]
    linarith only [abs_add_le (x-s.q*i.val) (x'-t.q*i.val), b,b']
  · rw [add_mul,add_sub_add_comm]
    linarith only [abs_add_le (w-s.q*s.c*i.val) (w'-t.q*t.c*i.val),c,c']
  · linarith only [abs_add_le z z',d,d']

lemma bar_add (h : s.Adds t u) (g) (hp : 0 ≤ p) (i x w z x' w' z') :
    P.bar g p u i (x+x') (w+w') (z+z') ≤ P.bar g p s i x w z + P.bar g p t i x' w' z' := by
  unfold bar; rw [P.line_add h]
  linarith only [mul_le_mul_of_nonneg_left (P.guard_add h g i x w z x' w' z') hp]

lemma bar_le_ray {a : ℝ} (hs : J.Fit s) (hp : p ≤ P.M) (ha : |a| ≤ 1)
    (hang : |a - s.c| ≤ g) (hz : |z| ≤ x) (i : P.points) :
    P.bar g p s i x (x*a) z ≤ P.ray s i x := by
  have v := mul_pos hs.pos (P.pos i)
  have w : |x*a - s.q*s.c*i.val| ≤ |x-s.q*i.val| + s.q*i.val*g := by
    rw [show x*a - s.q*s.c*i.val =
      (x-s.q*i.val)*a + s.q*i.val*(a-s.c) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul (s.q*i.val),abs_of_pos v]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) ha)
      (mul_le_mul_of_nonneg_left hang v.le)
  have h : |x-s.q*i.val| - s.q*P.d ≤ P.dev s i x := le_max_right ..
  refine add_le_add le_rfl (mul_le_mul hp ?_ (P.guard_nn ..) P.Mpos.le)
  rw [P.guard_le]
  exact ⟨⟨P.dev_nn ..,h⟩,by linarith only [h,w],
    by linarith only [h,hz,le_abs_self (x-s.q*i.val)]⟩

lemma bar_low (hs : J.Fit s) (hg : 0 ≤ g) (hp : p ≤ P.M) (i : P.points)
    (hx : |x| ≤ J.bottom) (hw : |w| ≤ J.bottom) (hz : |z| ≤ J.bottom) :
    P.bar g p s i x w z + J.E < 0 := by
  have v := mul_pos hs.pos (P.pos i)
  have q := le_mul_of_one_le_right hs.pos.le (P.one i)
  have b : J.bottom ≤ s.q*i.val / 4 := by
    unfold Job.bottom
    linarith only [q,hs.lo]
  have guard : P.guard g s i x w z ≤ 2 * (s.q*i.val) := by
    have d := mul_pos hs.pos P.dpos
    apply (P.guard_le ..).mpr
    refine ⟨⟨by positivity,?_⟩,?_,by linarith only [hz,b,d,v]⟩
    · have h := abs_sub (x) (s.q*i.val)
      rw [abs_of_pos v] at h
      linarith only [h,hx,b,d,v]
    · have c : |s.q*s.c*i.val| ≤ s.q*i.val := by
        rw [mul_right_comm,abs_mul,abs_of_pos v]
        exact mul_le_of_le_one_right v.le hs.ang
      linarith only [abs_sub w (s.q*s.c*i.val),hw,b,d,v,c,mul_nonneg v.le hg]
  have l := P.small.trans (le_mul_of_one_le_right P.Lpos.le (P.one i))
  have r : (s.q*i.val)/2 ≤ s.q*i.val - 2*x := by linarith only [(abs_le.mp hx).2,b]
  have a := mul_le_mul l r (by positivity) (mul_nonneg P.Lpos.le (P.pos i).le)
  unfold bar line
  linarith only [a,mul_le_mul hp guard (P.guard_nn ..) P.Mpos.le,
    P.budget hs,mul_le_mul_of_nonneg_left q P.Mpos.le,J.Epos]

lemma ray_low (hs : J.Fit s) (i : P.points) (hx : |x| ≤ J.bottom) :
    P.ray s i x + J.E < 0 := by
  have hb : |(0:ℝ)| ≤ J.bottom := by simpa using J.bottom_pos.le
  exact lt_of_le_of_lt (add_le_add (P.ray_bar ..) le_rfl)
    (P.bar_low hs le_rfl le_rfl i hx hb hb)

lemma bar_high (hs : J.Fit s) (i : P.points)
    (far : s.q*P.d / 2 ≤ P.guard g s i x w z) :
    P.line s i x + J.E ≤ P.bar g P.M s i x w z := by
  refine add_le_add le_rfl ?_
  linarith only [P.fee hs,mul_le_mul_of_nonneg_left far P.Mpos.le]

/-- Where the radial surcharge is unit-scale or less. -/
structure Near (s : Spot) (i : P.points) (x : ℝ) : Prop where
  fit : J.Fit s
  abs : |x-s.q*i.val| ≤ 2 * (s.q*P.d)

lemma ray_high (hs : J.Fit s) (i : P.points)
    (far : ¬P.Near s i x) :
    P.line s i x + J.E ≤ P.ray s i x := by
  have b := lt_of_not_ge (fun h => far ⟨hs,h⟩)
  have d : s.q*P.d ≤ P.dev s i x :=
    le_max_of_le_right (by linarith only [b])
  refine add_le_add le_rfl ?_
  linarith only [P.fee hs,mul_le_mul_of_nonneg_left d P.Mpos.le,J.Epos]

lemma guard_near (hs : J.Fit s) (i : P.points)
    (h : P.guard g s i x w z ≤ s.q*P.d) : P.Near s i x :=
  ⟨hs,by linarith only [((P.guard_le ..).mp h).1.2]⟩

variable {P} {i : P.points}

namespace Near

lemma scaled (h : P.Near s i x) :
    s.q * Real.exp J.margin < x ∧ x < s.q * Real.exp (J.W - J.margin) := by
  obtain ⟨l,u⟩ := abs_le.mp h.abs
  have e := P.dtarget _ (P.good _ i.property) (a := x / s.q)
    ⟨(le_div_iff₀ h.fit.pos).mpr (by linarith),(div_le_iff₀ h.fit.pos).mpr (by linarith)⟩
  exact ⟨(lt_div_iff₀' h.fit.pos).mp e.1,(div_lt_iff₀' h.fit.pos).mp e.2⟩

lemma gt (h : P.Near s i x) : s.q < x :=
  lt_of_le_of_lt (le_mul_of_one_le_right h.fit.pos.le (Real.one_le_exp J.margin_pos.le)) h.scaled.1

lemma lt (h : P.Near s i x) : x < s.q * J.Q :=
  h.scaled.2.trans_le (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [J.margin_pos])) h.fit.pos.le)

lemma x_pos (h : P.Near s i x) : 0 < x := h.fit.pos.trans h.gt

lemma band {y} (h : P.Near s i (Real.exp (-y))) : y ∈ J.band s.q :=
  (J.band_mem h.fit.pos).mpr ⟨h.gt,h.lt⟩


lemma target {y} (h : P.Near J.last i (Real.exp (-y))) : y ∈ J.target := by
  have e := h.scaled
  simp only [Job.last,one_mul,Real.exp_lt_exp] at e
  constructor <;> linarith

lemma err (h : P.Near s i x) :
    (1-J.τ) * (s.q*i.val) ≤ x ∧ x ≤ (1+J.τ) * (s.q*i.val) := by
  have a := abs_le.mp h.abs
  have b := mul_le_mul_of_nonneg_right P.dtiny h.fit.pos.le
  have c := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right h.fit.pos.le (P.one i)) J.τpos.le
  constructor <;> linarith

end Near

lemma guard_lateral (hs : J.Fit s) (hg : g ∈ Icc 0 1)
    (h : P.guard g s i x w z ≤ s.q*P.d) :
    |w - x*s.c| ≤ x * (g + 10*P.d) := by
  have n := P.guard_near hs i h
  have err := mul_le_mul n.abs hs.ang (abs_nonneg _) (n.abs.trans' (abs_nonneg _))
  have eq : w - x*s.c = (w - s.q*s.c*i.val) - (x-s.q*i.val)*s.c := by ring
  rw [eq]
  apply (abs_sub ..).trans
  rw [abs_mul]
  have j := mul_le_mul (show s.q*i.val - x ≤ _ by linarith only [(abs_le.mp n.abs).1])
    hg.2 hg.1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hs.pos.le P.dpos.le))
  linarith only [j,err,((P.guard_le ..).mp h).2.1,
    mul_le_mul_of_nonneg_right n.gt.le P.dpos.le,mul_pos n.x_pos P.dpos]

lemma guard_normal (hs : J.Fit s) (h : P.guard g s i x w z ≤ s.q*P.d) :
    |z| ≤ (1+2*J.ε)*x := by
  have n := P.guard_near hs i h
  have j := mul_le_mul n.gt.le (P.dtiny.trans J.τtiny)
    (by linarith [P.dpos]) n.x_pos.le
  linarith only [j,((P.guard_le ..).mp h).2.2,(abs_le.mp n.abs).1]

lemma guard_angle (hs : J.Fit s) (hg : g ∈ Icc 0 1) {a : ℝ}
    (h : P.guard g s i x (x*a) z ≤ s.q*P.d) :
    |a - s.c| ≤ g + 10*P.d := by
  have pos := (P.guard_near hs i h).x_pos
  have j := guard_lateral hs hg h
  rw [← mul_sub,abs_mul,abs_of_pos pos] at j
  exact le_of_mul_le_mul_left j pos

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
