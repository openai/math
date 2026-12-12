module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.DeficitCost

/-!
# The receipt

At sufficiently large hub height: a nonnegative bill of small mean,
paying simultaneous comparisons

* to observations from coefficients at all nearby radii;
* for the upper bounds, to fees.

We roll over bills rather than passing to limits under integrals.
No uniformity in observations needed, e.g. of their interpolation
constants.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

open MeasureTheory
open scoped EmbeddingLaw BigOperators
attribute [local instance] primes_fact

variable {B : ConicProfile F} {t : ℝ} {v : RPlace}

def Signal (h : ℝ) (z : Slip F v t) (W : J → ℝ) (U : ℝ) : Prop :=
  ∀ U' > U, ∀ᶠ l in atTop, ∀ a, vec (T.crest l a) ≠ 0 →
    z.2.log (scene M X l h) (z.1 ∘ vec (T.crest l a)) - t * depth e W a -
      (h + t*(infinity v / 2)) * breadth (Fin l → X) ≤ U' * l

structure Receipt (B : ConicProfile F) (A h : ℝ) (z : Slip F v t) (b : ℝ) : Prop where
  perk : PriceBounds B v z.1 z.2
  chip : T.bit A + 5*C*A*T.tax v z.1 ≤ b
  high : T.High B A h
  low {W q U} (w : Slosh S A W q) (sig : T.Signal h z W U) :
    T.target B ≤ U + b + 5*C*q

variable {A h : ℝ}

variable {T}
theorem Receipt.nonneg (ha : 0 < A) {z : Slip F v t} {b}
    (rc : T.Receipt B A h z b) : 0 ≤ b :=
  (add_nonneg (T.bit_pos ha).le (mul_nonneg (by have := T.pos; positivity)
    T.tax_nonneg)).trans rc.chip

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
variable {V : Set RPlace} {r : Roof F V}

variable (T)
theorem receipt {D : Sheet r.bench V t} (bridge : D.Bridge)
    (hv : v ∈ V) (ha : 0 < A) (ht : t = A*d.lam) (high : T.High r.bench A h) :
    ∃ g, Fund (D.joint v hv) g (21*T.spend A) ∧
      ∀ᵐ z ∂(D.joint v hv), T.Receipt r.bench A h z (g z) := by
  choose l hl a hp using T.pearl high ha
  obtain ⟨g,fg,roll⟩ := Fund.roll fun n => by
    have hp' : 0 < (l n : ℝ) := Nat.cast_pos.mpr (hp n).length
    exact ((T.toll_fund bridge ha ht (hp n) hv).div hp'.le).raise (mul_div_cancel_right₀ _ hp'.ne').le
  have c := T.pos
  have bit := (T.bit_pos ha).le
  refine ⟨_, (((Fund.const bit).add
    ((T.tax_fund D hv).scale (show 0 ≤ 5*C*A by positivity))).add fg).raise ?_, ?_⟩
  · rw [T.spend_eq]; linear_combination 4*bit
  filter_upwards [roll,fg.clean,D.ae_perks v hv] with z hroll clean perk
  let q₀ := 5*C*A*T.tax v z.1
  have nn : 0 ≤ q₀ := mul_nonneg (by positivity) T.tax_nonneg
  refine ⟨perk,le_add_of_nonneg_right clean,high,?_⟩
  intro W q U w sig
  rw [add_assoc,← sub_le_iff_le_add]
  apply le_of_forall_gt_imp_ge_of_dense
  intro U' hU
  have hstep : T.target r.bench - (U' + T.bit A + 5*C*q) ≤ g z := by
    apply hroll
    filter_upwards [(tendsto_atTop_mono hl tendsto_id).eventually (sig U' hU)] with n hs
    have hp' : 0 < (l n : ℝ) := Nat.cast_pos.mpr (hp n).length
    rw [le_div_iff₀ hp', toll, locker]
    have sl := T.depth_slosh (hp n) w
    rw [← ht] at sl
    dsimp only [q₀] at nn
    linear_combination
      (l n : ℝ) * (hp n).value + T.value_mul r.bench (hp n).length h (a n) +
      hs _ (hp n).ne + sl + (l n : ℝ) * nn
  dsimp only [q₀] at nn
  linarith only [hstep,nn]

section
omit [CharZero F] [Algebra.IsAlgebraic ℚ F]

variable {q : ℝ} {W : J → ℝ} {σ : F →+* completedAt v}

-- As in ShearCalibration
theorem slosh_margin (ha : 0 < A) (hg : s.Good S A v (σ.comp i))
    (w : Slosh S A W q) (hq : q < 1/2) :
    Margin S A W (s.h v (σ.comp i)) (min (A*T.tax v σ) (1/2) + q) := by
  have mar := T.matched_margin ha hg
  refine ⟨add_nonneg mar.nonneg w.nonneg, ?_, fun j => ?_⟩
  · linarith only [min_le_right (A*T.tax v σ) (1/2), hq]
  have hm := mar.bound j
  unfold matched at hm
  field_simp at hm ⊢
  linear_combination hm + (abs_le.mp (w.bound j)).1

end

variable {T}

theorem Receipt.upper (ha : 0 < A) (ht : t = A*d.lam)
    {z : Slip F v t} (hg : s.Good S A v (z.1.comp i)) {b}
    (rc : T.Receipt r.bench A h z b)
    {W q} (w : Slosh S A W q) (hq : q < 1/2)
    {f : ValuationType} [CompleteSpace f.Top] (o : Dock v f) {x : J → f.Top}
    (hx : Inside e s.m W x) (ne : vec ((o.port z.1 x).evalM T.board) ≠ 0) :
    T.pulse o z.1 z.2 x h ≤ T.target r.bench + b + 5*C*q := by
  subst t
  have := T.pos
  refine (T.pulse_upper r o z.1 rc.high.le ha rfl (T.slosh_margin ha hg w hq) hx ne rc.perk).trans ?_
  linear_combination
    rc.high.tight + 4*C*min_le_left (A*T.tax v z.1) (1/2) +
    T.offset_tax ha (σ := z.1) + T.pit_slosh ha w + rc.chip

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
