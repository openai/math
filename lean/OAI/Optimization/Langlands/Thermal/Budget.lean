module

public import OAI.Optimization.Langlands.Thermal.Response
public import OAI.NumberTheory.Langlands.Degree.HN

/-!
# The common-target budget
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}
variable {P : Probe C} {W : Lens C} {c d : ℝ} {T T' : Score P.L}

/-- Finite probability weights. -/
structure Votes (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  nn (i) : 0 ≤ w i
  sum : ∑ i, w i = 1

namespace Votes

variable {ι : Type*} [Fintype ι] (v : Votes ι)

def av (f : ι → ℝ) : ℝ := ∑ i, v.w i * f i

theorem const (x) : v.av (fun _ => x) = x := by simp [av, ← Finset.sum_mul, v.sum]

theorem add (f g : ι → ℝ) : v.av (fun i => f i + g i) = v.av f + v.av g := by
  simp [av, mul_add, Finset.sum_add_distrib]

theorem sub (f g : ι → ℝ) : v.av (fun i => f i - g i) = v.av f - v.av g := by
  simp [av, mul_sub, Finset.sum_sub_distrib]

theorem mul (x : ℝ) (f : ι → ℝ) : v.av (fun i => x * f i) = x * v.av f := by
  simp [av, mul_left_comm _ x, Finset.mul_sum]

theorem div (f : ι → ℝ) (x : ℝ) : v.av (fun i => f i / x) = v.av f / x := by
  simp [av, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem mono {f g} (h : ∀ i, f i ≤ g i) : v.av f ≤ v.av g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (v.nn i)

theorem congr {f g} (h : ∀ i, f i = g i) : v.av f = v.av g := by rw [funext h]

theorem le {f x} (h : ∀ i, f i ≤ x) : v.av f ≤ x := (v.mono h).trans_eq (v.const x)

theorem ge {f x} (h : ∀ i, x ≤ f i) : x ≤ v.av f := (v.const x).symm.trans_le (v.mono h)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ι → ℝ}

theorem integrable (h : ∀ i, Integrable (G · i) μ) :
    Integrable (fun x => v.av (G x)) μ :=
  integrable_finsetSum _ fun i _ => (h i).const_mul _

theorem integral (h : ∀ i, Integrable (G · i) μ) :
    (∫ x, v.av (G x) ∂μ) = v.av (fun i => ∫ x, G x i ∂μ) := by
  unfold av
  rw [integral_finsetSum _ (fun i _ => (h i).const_mul _)]
  simp_rw [integral_const_mul]

end Votes

theorem av_eq {C : Climate} (f : C.Index → ℝ) :
    𝔼 i, f i = ∑ i, f i / C.N := by
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  simp [Climate.Index]

def Lens.v (W : Lens C) : Votes C.Index where
  w i := W.M i / C.N
  nn _ := div_nonneg ((W.bot _).symm.trans_le (W.mono _ bot_le)) C.Npos.le
  sum := (av_eq _).symm.trans W.total

theorem Lens.av (W : Lens C) (f) : W.v.av f = 𝔼 i, W.M i * f i := by
  rw [av_eq]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [Lens.v]
  ring

theorem Climate.blend (C : Climate) (x : ℝ) : C.θ * x + C.r * x = x := by
  rw [← add_mul, C.θr, one_mul]

namespace Pulse

open Probability.Langlands

variable (s : Pulse P W)

/-- Root response. -/
def red (c : ℝ) (T) (x) := s.p c none T x

/-- Average outgoing response. -/
def blue (c : ℝ) (B : C.Index → Score P.L) (x) := 𝔼 i, s.p c (some i) (B i) x

def bill (c : ℝ) (x) := C.r * C.θ / c * (s.h x).toReal

/-- Value on affordable cuts. -/
def value (c : ℝ) (G : Legs C P.L) (x) :=
  C.θ * s.red c (G.X none) x + C.r * s.blue c (fun i => G.X (some i)) x - s.bill c x

abbrev S (c : ℝ) (G) := (s.D c G).hn

theorem bill_nn (hc : 0 < c) (x) : 0 ≤ s.bill c x :=
  mul_nonneg (div_nonneg (mul_nonneg C.rpos.le C.θpos.le) hc.le)
    (EReal.toReal_nonneg (s.nonneg x))

theorem value_eq (hc : 0 < c) (G) {x} (hx : s.h x ≠ ⊤) :
    (s.value c G x : EReal) = s.D c G x := by
  have low : s.h x ≠ ⊥ := ((show (⊥:EReal) < 0 by simp).trans_le (s.nonneg x)).ne'
  rw [s.formula hc, value, EReal.coe_sub, bill, EReal.coe_mul _ (s.h x).toReal,
    EReal.coe_toReal hx low]
  rfl

theorem affordable (hc : 0 < c) (G z) : s.h ((s.S c G).ge z) ≠ ⊤ := by
  intro hx
  apply (s.D c G).hn_ge_ne_bot z
  rw [s.formula hc, hx, EReal.coe_mul_top_of_pos (div_pos (mul_pos C.rpos C.θpos) hc)]
  simp

theorem strike (hc : 0 < c) (G z) :
    s.value c G ((s.S c G).ge z) - z * rk ((s.S c G).ge z)
      = callPayoff (s.S c G).law z := by
  rw [← Degree.profit_eq_callPayoff, sub_eq_iff_eq_add, ← EReal.coe_eq_coe_iff,
    s.value_eq hc G (s.affordable hc G z)]
  exact ((s.D c G).opt_hn_ge z).degree_eq

theorem major (hc : 0 < c) (G) {x} (hx : s.h x ≠ ⊤) :
    s.value c G x ≤ (s.S c G).pair (.ind x) := by
  rw [← EReal.coe_le_coe_iff, s.value_eq hc G hx]
  exact (s.D c G).le_pair_hn x

theorem cheap (y) : s.h (s.e y) ≠ ⊤ := by simp [s.free]

theorem value_rect (hc : 0 < c) (G y) :
    s.value c G (s.e y) = C.θ * (G.X none).pair (.ind y)
      + C.r * W.v.av (fun i => (G.X (some i)).pair (.ind y)) := by
  simp only [value, red, blue, s.rect hc _ (G.bounded _), bill, s.free, W.root, W.norm,
    one_mul, EReal.toReal_zero, mul_zero, sub_zero, W.av]
  rfl

theorem S_mean (hc : 0 < c) (G) :
    (s.S c G).mean = C.θ * (G.X none).mean + C.r * W.v.av (fun i => (G.X (some i)).mean) := by
  have v := s.value_eq hc G (s.cheap ⊤)
  rw [s.value_rect hc, show s.e ⊤ = ⊤ by simp] at v
  rw [Degree.mean_hn, ← EReal.coe_eq_coe_iff, Degree.coe_total, ← v]
  simp

theorem red_ceiling (hc : 0 < c) (h : T.Bounded) (x z) :
    s.red c T x - z * rk x ≤ callPayoff T.law z := by
  simpa [red, W.root, W.norm] using s.ceiling hc none h x z

theorem blue_ceiling (hc : 0 < c) {B : C.Index → Score P.L} (h : ∀ i, (B i).Bounded) (x z) :
    s.blue c B x - z * rk x ≤ W.v.av (fun i => callPayoff (B i).law z) := by
  rw [W.av, ← W.balance x, Finset.mul_expect, blue, ← Finset.expect_sub_distrib]
  exact av_mono fun i => s.ceiling hc _ (h i) x z

theorem bill_le (hc : 0 < c) (G z) :
    s.bill c ((s.S c G).ge z) + callPayoff (s.S c G).law z ≤
      C.θ * callPayoff (G.X none).law z +
      C.r * W.v.av (fun i => callPayoff (G.X (some i)).law z) := by
  rw [← s.strike hc, value]
  let x := (s.S c G).ge z
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (s.red_ceiling hc (G.bounded none) x z) C.θpos.le)
    (mul_le_mul_of_nonneg_left (s.blue_ceiling hc (fun i => G.bounded (some i)) x z) C.rpos.le))
  linarith [C.blend (z * rk x)]

theorem cap (hc : 0 < c) (G z) :
    callPayoff (s.S c G).law z ≤
      C.θ * callPayoff (G.X none).law z +
      C.r * W.v.av (fun i => callPayoff (G.X (some i)).law z) :=
  (le_add_of_nonneg_left (s.bill_nn hc _)).trans (s.bill_le hc G z)

def Pair (T : Score P.L) (x : W.K) := (s.e.mapScore T).pair (.ind x)

theorem budget (hc : 0 < c) (h : T.Bounded) {x} (hx : s.h x ≠ ⊤) :
    C.θ * (s.red c T x - s.Pair T x) +
    C.r * (s.blue c (fun _ => T) x - s.Pair T x) ≤ s.bill c x := by
  let G : Legs C P.L := ⟨fun _ => T, fun _ => h⟩
  have hn : s.e.mapScore T = s.S c G := by
    apply Degree.IsHN.eq
    intro z
    apply Degree.isOpt_iff.mpr
    rw [RankHom.ge_mapScore, ← s.value_eq hc G (s.cheap _), EReal.coe_le_coe_iff,
      s.value_rect hc, RankHom.rk_apply, s.unit, one_mul, Degree.profit_eq_callPayoff]
    have e := s.cap hc G z
    simp only [G, Votes.const, C.blend] at e ⊢
    rw [Score.pair_ind_ge h.l2.l1, mul_comm _ z]
    exact add_le_add_left e _
  have e := s.major hc G hx
  rw [← hn] at e
  change C.θ * s.red c T x + C.r * s.blue c (fun _ => T) x - _ ≤ s.Pair T x at e
  linarith [C.blend (s.Pair T x)]

/-- Residual charge allowance after paying the root's shortfall. -/
def slack (c : ℝ) (T) (x) := s.bill c x - C.θ * (s.red c T x - s.Pair T x)

theorem slack_nn (hc : 0 < c) (h : T.Bounded) {x} (hx : s.h x ≠ ⊤) :
    0 ≤ s.slack c T x := by
  apply sub_nonneg.mpr
  refine (le_add_of_nonneg_right ?_).trans (s.budget hc h hx)
  exact mul_nonneg C.rpos.le (sub_nonneg.mpr (s.average_floor hc h _))

theorem fund (hc : 0 < c) {b} (hb : 0 ≤ b) (h : T.InRange (-b) b) {x}
    (hx : s.h x ≠ ⊤) (i) :
    s.p c (some i) T x ≤ s.q b (some i) T x + (C.N / C.r) * s.bill c x := by
  apply sub_le_iff_le_add'.mp
  apply (av_one (fun j => sub_nonneg.mpr (s.q_le hc hb (some j) h x)) i).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ C.rpos, mul_assoc, Finset.expect_sub_distrib,
    s.q_average hb h, mul_comm _ C.r]
  apply mul_le_mul_of_nonneg_left _ C.Npos.le
  refine (le_add_of_nonneg_left ?_).trans (s.budget hc h.bounded hx)
  exact mul_nonneg C.θpos.le (sub_nonneg.mpr (s.root_floor hc h.bounded _))

end Pulse
end OAI.Optimization.Langlands.Thermal

