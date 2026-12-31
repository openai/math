module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI

/-!
# Compression in two stages

Fee here measures a directional loss seen by the coarser label. Toll
bounds the fee in short games (separated periods). We amplify by
convexity along the ray of the fine compression, to remove the short
period restriction; the CAT(0) energy argument in Swap now applies to
the original game.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

open Pair.Fit

def price (d : Budget) := baseFee d + d.L * d.ε
def loss (d : Budget) := priceFee d + price d
def total (d : Budget) := matchFee d + √(2 * loss d)
def plastic (d : Budget) := thermalC * (d.L + 1) * d.ε ^ (1 / 16 : ℝ)

lemma tiny_pay : Tiny price := tiny_base.add (tiny_ε.mul_left tame_L)
lemma tiny_loss : Tiny loss := tiny_price.add tiny_pay
lemma tiny_total : Tiny total := tiny_match.add (tiny_loss.const_mul 2).sqrt

variable [ThermalAPI]

lemma tiny_plastic : Tiny plastic :=
  (tiny_ε.rpow _).mul_left
    ((Tame.const _ (zero_le_one.trans one_le_thermalC)).mul (tame_L.add (.const _)))

private lemma ray (good : Good H w) (ht : 0 ≤ T) {t : ℝ} (h : 0 ≤ t) (k : t ≤ 1) (b : Box ι) :
    b.thermal H (t * T) = interp 0 (b.thermal H T) t := by
  have e := good.thermal.ray b (M := finiteKit.unit) none ht h k
  simp only [← Box.W_zero, Box.W_none] at e
  conv_rhs at e =>
    rw [← zero_tens_zero, interp_tens]
  have e := congrArg split e
  rw [split_tens, split_tens] at e
  exact (Prod.mk.inj e).1

private lemma ice_zero (good : Good H w) (b : Box ι) :
    b.thermal H 0 = 0 := by
  simpa using ray good zero_le_one le_rfl zero_le_one b

section
variable [ReadingComparisonResults] [RealAPI] [RayAPI] [ReadAPI] [Subsingleton B]
    (g : Game s H D w T) (m : Match s)
    (small : d.L * d.δ ≤ 1 / 8)
include small

private lemma pay (ht : 0 < T) (short : Shortens w d.ε s.f s.c g.J T g.x) :
    g.price m ≤ price d * T * w := by
  obtain ⟨t, h, k, D', J', x', a, len, f, wide⟩ := short
  let q : Game s H D' w (t * T) := ⟨J', x', a⟩
  have pays := q.pay_short m (by positivity) small wide
  unfold Game.price at pays ⊢
  rw [show q.length = t * g.length from len] at pays
  have close : dist (q.guest m) (interp 0 (g.guest m) t) ≤ d.ε * (t * T) * √w := by
    nth_rw 1 [← push_zero H m.e, ← zero_tens_zero]
    rw [Game.guest, Game.guest, ray g.good g.time h.le k, ← push_interp, interp_tens]
    simp; exact f
  have slack := le_trans
    (le_trans (le_abs_self _) (abs_entropy_sub (.fst ..) (q.guest m) (interp 0 (g.guest m) t)))
    ((mul_comm ..).trans_le ((mul_le_mul_of_nonneg_left close (Real.sqrt_nonneg _)).trans
      (smoke_budget q d.positive.le)))
  have conv := entropy_interp_le (.fst ..) 0 (g.guest m) h.le k
  rw [entropy_zero] at conv
  apply le_of_mul_le_mul_left _ h
  unfold price
  linarith only [slack, conv, pays]

private lemma double (short : 0 < T → Shortens w d.ε s.f s.c g.J T g.x) :
    |g.price m| ≤ loss d * T * w ∧
    dist (heat (.fst ..) (g.guest m) T) g.target ≤ total d * T * √w := by
  rcases g.time.eq_or_lt with h|h
  · subst T
    obtain ⟨x, y, _⟩ := g.active.fine.calib.zero rfl
    obtain ⟨_, z, _⟩ := g.active.coarse.calib.zero rfl
    rw [Game.price, Game.length, calLen, Game.target, Game.guest,
      Game.Yf, Game.Yc, y, z, x, ice_zero g.good, ice_zero g.good]
    simp
  have a := pay g m small h (short h)
  obtain ⟨p, hp⟩ := Audience.exists_pair g h
  have b := (abs_le.mp (hp.price m)).1
  refine ⟨?_, hp.match_heat m (tiny_loss.nonneg d) ?_⟩
  · unfold loss
    have tm := g.time
    have pos := g.good.pos
    have c := tiny_price.nonneg d
    have k := tiny_pay.nonneg d
    rw [abs_le, add_mul, add_mul]
    refine ⟨?_, a.trans (le_add_of_nonneg_left (by positivity))⟩
    linarith only [b, p.drop_nonneg g, show 0 ≤ price d * T * w by positivity]
  · unfold loss
    linarith only [a, b]
end

section
variable [Subsingleton B] {M : Lab finiteKit}
    {m : Msg ι B M} {J : Mark ι B D} {x : State H D.lab}

private lemma calc_one (a : OK w m J T x)
    {c : Cell} {r σ : ℝ} (slice : Slice c r σ s.b)
    (h : m.σ = fun _ => σ) (flat : m.smooth = none)
    (gd : (box ι c).Good d.ε) :
    let u := Real.log J.J.vol - Fintype.card ι * Real.log s.b
    let y := (box ι c).thermal H T
    |calLen w m J T x - lon y - (u * T * w + lon x)| ≤ plastic d * T * w ∧
    |calSq w m J T x - dist y 0 ^ 2 - (u * T ^ 2 * w + dist x 0 ^ 2)| ≤ plastic d * T ^ 2 * w := by
  let := a.mark.lattice
  dsimp only
  have e : volumeTerm m J.J =
      Real.log J.J.vol - Fintype.card ι * Real.log s.b + (box ι c).logBins := by
    rw [volumeTerm, h, Finset.prod_const, Finset.card_univ,
      Real.log_div (IsML.vol_pos _).ne' (pow_ne_zero _ slice.pos.ne'), Real.log_pow,
      ← slice.side, Cell.side, Real.log_mul (by positivity) slice.pos.ne']
    simp only [Box.logBins, box, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have drift : thermalC * dimCost ι * d.ε ^ (1 / 16 : ℝ) ≤ plastic d := by
    have := one_le_thermalC
    have := d.positive
    unfold plastic dimCost
    gcongr
    exact s.setup.dim
  have := a.good.pos
  have := a.nonneg

  constructor
  · have b := a.good.thermal.length _ m.smooth d.positive.le d.upper gd a.nonneg
    rw [Box.lon_state, ← abs_neg] at b
    rw [calLen, backLen, e]
    refine le_trans ?_ ((le_trans b (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right drift a.nonneg) a.good.pos.le)))
    exact le_of_eq (congrArg _ (by ring))
  · have b := a.good.thermal.calibrated _ m a.msg (by simp [Box.Supports, flat])
      d.positive.le d.upper gd a.nonneg
    rw [flat, ← Box.W_zero, Box.W_none, dist_tens_zero_sq, dist_self,
      zero_pow (by decide), add_zero, ← abs_neg] at b
    rw [calSq, cal, e]
    refine le_trans ?_ ((le_trans b (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right drift (sq_nonneg _)) a.good.pos.le)))
    exact le_of_eq (congrArg _ (by ring))

end

private structure Tight (d : Budget) : Prop where
  small : d.L * d.δ ≤ 1 / 8
  matching : d.L * d.ε ≤ 1
  entropy : loss d ≤ d.L⁻¹
  heat : total d ≤ d.L⁻¹
  calibration : 2 * plastic d ≤ d.L⁻¹

open _root_.Filter
private lemma tight : ∀ᶠ d in sharp, Tight d := by
  filter_upwards [(tiny_δ.mul_left tame_L).against (1 / 8),
      (tiny_ε.mul_left tame_L).against 1, tiny_loss.done, tiny_total.done,
      (tiny_plastic.const_mul 2).done] with d a b c r e
  exact ⟨a, b, c, r, e⟩

omit [ThermalAPI] in
private lemma rebalance (k : Tight d) {u x y f c : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ T)
    (h : |f - y - u| ≤ plastic d * T * w) (r : |c - x - u| ≤ plastic d * T * w) :
    |f + x - (c + y)| ≤ d.L⁻¹ * T * w := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right k.calibration ht) hw)
  rw [abs_le] at h r ⊢
  constructor <;> linarith only [h, r]

variable [ReadingComparisonResults] [RealAPI] [RayAPI] [ReadAPI]

private lemma work [Subsingleton B] (k : Tight d) (m : Match s) :
    Works d.L d.ε s.f s.c m.e := by
  intro w H D J T x a short
  let g : Game s H D w T := ⟨J, x, a⟩
  have := g.time
  have := g.good.pos
  have p := double g m k.small short
  rw [Game.price, abs_neg] at p
  refine ⟨p.1.trans (by gcongr; exact k.entropy),
    p.2.trans (by gcongr; exact k.heat), ?_⟩
  obtain ⟨h, j⟩ := calc_one a.fine s.restSlice s.setup.fine s.setup.fine_none s.rest_good
  obtain ⟨r, o⟩ := calc_one a.coarse s.auxSlice s.setup.coarse s.setup.coarse_none s.aux_good
  exact ⟨rebalance k g.good.pos.le g.time h r, rebalance k g.good.pos.le (sq_nonneg _) j o⟩

theorem twiceAPI : TwiceAPI := by
  constructor
  apply Classical.epsilon_spec (p:=Laws)
  obtain ⟨n, _, p⟩ := exists_order tight 0
  use n
  intro L ε ι B _ _ _ F C f c aux rest P W R b σ τ σ₀ g N accuracy setup
  obtain ⟨d, k, rfl, rfl⟩ := p accuracy
  let s : Job ι B d F C := ⟨f, c, aux, rest, P, W, R, b, σ, τ, σ₀, g, N, setup⟩
  obtain ⟨m⟩ := s.matching k.matching
  exact ⟨_, work k m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
