module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Roam

/-!
# The mean step

An integer wager is placed at each far vertex (acting on the
corresponding row). Analysis of mean effect per low vertex
reduces to estimations one edge at a time.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

open Real Word Incidence Incidence.Packets Packets.Smooth Panel RankMotion
open scoped Ac Classical
open _root_.NumberField

local notation "G" => AbsGal ℚ
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K) (R : Rows G K)
variable {a b n k N : ℕ}
variable {L₀ L : GField} {l : L₀ ≤ L} {bad : Set (FinPlace ℚ)}
variable {η μ T r A B d ε : ℝ}


structure Offer (k : ℕ) where
  net : Finset (FinPlace ℚ)
  chip : FinPlace ℚ → Fin k → ℝ
  cut : ℝ → ℤ

def band (η T : ℝ) := Set.Icc 0 (exp (-η*T))

structure Drift (η μ T s y : ℝ) (q : FinPlace ℚ) : Prop where
  x : s ∈ band η T
  bound : |y| ≤ μ + 5
  link : |log q.q - T - s - y| ≤ exp (-(T^2))

namespace Offer

def stack (o : Offer k) (q : FinPlace ℚ) (x : ℝ) :=
  ∑ j, o.chip q j * x ^ j.val

variable (t : FinPlace ℚ → 𝓞 E)

/-- Detected Taylor coefficients before pivot selection. -/
def chipRow (o : Offer k) (i : Axis E) (l : Slot E k) :=
  ∑ q ∈ o.net, weight q * o.chip q l.1 * actionRow i (t q) l.2

variable (b₀ : Nib E k)

def act (o : Offer k) (q : FinPlace ℚ) (s) (i) :=
  o.stack q (b₀.W s) * actionRow b₀.row (t q) i

def play (o : Offer k) (y) (q) := o.cut y • t q

structure Wins (η μ T : ℝ) (w : Walk) (o : Offer k) : Prop where
  window : ∀ q ∈ o.net, |log q.q - T| ≤ μ
  free : ∀ q ∉ o.net, ∀ j, o.chip q j = 0
  aim : o.chipRow t b₀.row = b₀.p.w
  size {s y q} : Drift η μ T s y q → house (o.play t y q:E) ≤ w.size
  read {s y q} : Drift η μ T s y q → ∀ i, |b₀.received (o.play t y q) i| ≤ w.read
  snap {s y q} : Drift η μ T s y q →
    ∀ i, |w.steps * b₀.received (o.play t y q) i -
      2*(μ+4) * o.act t b₀ q s i| ≤ w.error / 2
  bias (s) : s ∈ band η T → ∀ f : ℝ, |f - (2*(μ+4))⁻¹| ≤ sharp η T →
    ∀ i, |(2*(μ+4)*f - 1)*b₀.desired s i| ≤ w.error / 2

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable (P : Packet l bad η μ T X)

def choice (j : P.far.I) := P.c - P.far.slope j - T

theorem low (i) : offset P i ∈ band η T := by
  obtain ⟨l, r⟩ := P.slope_low i.1 i.2
  unfold offset
  exact ⟨by linarith, by linarith⟩

theorem drift (i j) (hp : P.prob i j ≠ 0) :
    Drift η μ T (offset P i) (choice P j) (P.prime i j) := by
  refine ⟨low .., ?_, ?_⟩
  · rw [choice, abs_le]
    obtain ⟨l, r⟩ := P.center
    constructor <;> linarith [abs_le.mp (P.slope_far j)]
  · convert (P.link _ _ hp).log using 2
    unfold offset choice
    ring

variable {t b₀} {o : Offer k} {w : Walk} (h : Wins t b₀ η μ T w o)
include h

lemma expected (s) (l) :
    (∑ q ∈ o.net, weight q * o.act t b₀ q s l) = b₀.desired s l := by
  rw [Nib.desired, ← h.aim]
  simp only [act, stack, chipRow, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma sample (s) (l) (i) :
    (∑ j, P.prob i j * o.act t b₀ (P.prime i j) s l) = P.factor i * b₀.desired s l := by
  rw [← expected h, Finset.mul_sum]
  calc
    _ = ∑ j, ∑ q ∈ o.net, ({q}:Set _).indicator (fun _ => P.prob i j) (P.prime i j) *
          o.act t b₀ q s l := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Set.indicator]
      intro hz
      right
      simp [act, stack, h.free _ hz]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q hq => by
        rw [← Finset.sum_mul, P.mass i q (h.window q hq), mul_assoc]

lemma match_play (i) (l) :
    |w.steps * ∑ j, P.prob i j * b₀.received (o.play t (choice P j) (P.prime i j)) l -
      b₀.desired (offset P i) l| ≤ w.error := by
  let a := 2*(μ+4)
  have noise :
      |w.steps * ∑ j, P.prob i j * b₀.received (o.play t (choice P j) (P.prime i j)) l -
        a * (P.factor i * b₀.desired (offset P i) l)| ≤ w.error/2 := by
    rw [← sample P h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ j, P.prob i j * (w.error/2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hp : P.prob i j = 0
        · simp [hp]
        rw [mul_left_comm _ (P.prob i j), mul_left_comm a (P.prob i j), ← mul_sub, abs_mul,
          abs_of_nonneg (P.graph.prob _ _).1]
        exact mul_le_mul_of_nonneg_left (h.snap (drift P i j hp) l) (P.graph.prob _ _).1
      _ = _ := by rw [← Finset.sum_mul, P.graph.sum, one_mul]
  unfold a at noise
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp noise,
    abs_le.mp (h.bias _ (low P i) _ (P.coeff i) l)]

/-- Descent to a step given the far Frobenius comparison. -/
theorem step
    (lift : ∀ i j, P.prob i j ≠ 0 →
      red n (R.coeff (lift P.far j * (pin P i)⁻¹)) = c.red n (t (P.prime i j))) :
    Nonempty (Step c R P b₀ n w) := by
  refine ⟨{
    kick := fun j => (o.cut (choice P j)) • redVec n (R.row (Shift.lift P.far j))
    z := fun i j => o.play t (choice P j) (P.prime i j)
    note := fun i j hp => ⟨?_, h.size (drift P i j hp)⟩
    read := fun i j hp => h.read (drift P i j hp)
    drift := match_play P h
  }⟩
  rw [map_zsmul, play, map_zsmul]
  congr 1
  exact (R.dot_red ..).trans (lift i j hp)

end Offer
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
