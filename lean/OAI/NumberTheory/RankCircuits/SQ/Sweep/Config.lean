/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Meter.Dial
public import OAI.NumberTheory.RankCircuits.SQ.Net
public import OAI.NumberTheory.RankCircuits.SQ.Dice.Slide
public import OAI.NumberTheory.RankCircuits.SQ.Dice.Path

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}

/-- Sweep configuration. Card speeds are `alpha`, activation probabilities
`2 * alpha * radius`. `stop` bounds the desired output; `wall i` bounds a
target; `bias i` is a cutoff used for forcing. -/
structure Sweep (k : Setup z) (I : Deck) where
  s : I → Slot
  group : I → I
  side : I → Bool
  pair {i j} : group i = group j → side i = side j → i = j
  apart {i j} : group i ≠ group j → (s i).Apart (s j)
  good (i : I) : (s i).Good k.g

  A : ℝˢ
  stop : ℝˢ
  η : ℝˢ
  wall : I → ℝˢ
  radius : I → ℝˢ
  fine : 0 < η ∧ k.g.Tiny η ∧ k.f.Mod η⁻¹
  span_ok : k.Live A
  stop_ok : k.Live stop
  wall_ok (i) : k.Live (wall i)
  radius_ok (i) : k.Live (radius i)
  room : stop + 2 ≤ A
  cover (i) : wall i + radius i + 2 ≤ A
  aligned : Mark η A
  stop_mark : Mark η stop
  wall_mark (i) : Mark η (wall i)
  radius_mark (i) : Mark η (radius i)

  kappa : ℝˢ
  alpha : I → ℝˢ
  tilt_ok : k.Live kappa
  speed_ok (i) : k.Live (alpha i)
  limit (i) : 2 * alpha i * radius i ≤ 1/3

  bias : I → ℝˢ
  bias_mark (i) : Mark η (bias i)
  bias_bound (i) : |bias i| ≤ radius i
  trigger (i) : bias i = -(radius i) ∨ bias i + wall i ≤ stop
  force : 0 ≤ ∑ i, alpha i * (s i).nu * bias i

/-- Uniform trial. -/
def Trial.uniform (D : NSA.Obj.{0}) [z.G.Small D] [Nonempty D]
    (sm : k.W.Small D) : Trial k :=
  letI := z.G.small_hFinite D
  { D
    dist := HDist.unif D
    robust := by
      let := sm
      have p := z.G.small_card_pos D
      refine ⟨_,p.le, (by xrtrop only [k.W.small_mod D]), fun f l h x => ?_⟩
      rw [rexpect_unif l, mul_div_cancel₀ _ p.ne']
      exact Scale.single_le_sum l h x }

theorem Trial.uniform_avg (D : NSA.Obj.{0}) [z.G.Small D] [Nonempty D]
    (sm : k.W.Small D) (f : D → z.G.R) (l : Legal f := by legal) :
    (Trial.uniform D sm).avg f = Scale.sum f / z.G.res (hcard D) :=
  letI := z.G.small_hFinite D
  rexpect_unif (f := f) l

namespace Sweep

variable (q : Sweep k I)

theorem good_f (i) : (q.s i).Good k.f := by xtrop only [q.good i]

def bank : Bank k I := ⟨q.s,q.good_f⟩

/-- Finer step, for sliding. -/
def dt := q.η / hnceil (k.W.v ^ 2)

theorem dt_ok :
    0 < q.dt ∧ k.g.Tiny q.dt ∧ k.W.Mod q.dt⁻¹ ∧ k.f.Tiny (q.dt * k.W.v) := by
  unfold dt; xtrop +cash only [q.fine]

theorem refines : Mark q.dt q.η :=
  ⟨hnceil (k.W.v ^ 2),0,by unfold dt; xtrop +cash⟩

def rail {r} (m : Mark q.η r) (h : k.Live r) : Rail z.G r q.η :=
  Rail.make m q.fine.1 h.1 (by xtrop only [h]) (by xtrop only [q.fine])

def finer {r} (m : Mark q.η r) (h : k.Live r) : Rail z.G r q.dt :=
  Rail.make (q.refines.trans m) q.dt_ok.1 h.1 (by xtrop only [h]) (by xtrop only [q.dt_ok])

def tape := q.rail q.aligned q.span_ok
def ticks := q.finer q.aligned q.span_ok
def roll (i) := q.finer (q.radius_mark i) (q.radius_ok i)

/-- Currency units, in residue. -/
def ε := z.G.res q.dt
def α (i) := z.G.res (q.alpha i)
def κ := z.G.res q.kappa
def r (i) := z.G.res (q.radius i)
def p (i) := 2 * q.α i * q.r i

def offset (i : I) : Trial k :=
  Trial.uniform (q.roll i).grid.cell
    ((q.roll i).small_cell (by xtrop only [q.radius_ok i]) q.dt_ok.2.2.1)

def game : Game k I where
  b := q.bank
  group := q.group
  side := q.side
  pair := q.pair
  apart := q.apart
  off := q.offset
  p := q.p
  ok i := by
    unfold p α r
    constructor <;> xrtrop only [q.speed_ok i,q.radius_ok i,q.limit i]

theorem ε_ok :
    0 < q.ε ∧ k.g.Tiny q.ε ∧ k.W.Mod q.ε.val⁻¹ ∧ k.f.Tiny (q.ε.val * k.W.v) := by
  unfold ε; xrtrop only [q.dt_ok]

/-- Unit at g, residue of numeric input. -/
@[trop_unfold]
def UnitOf (k : Setup z) (x : z.G.R) (u : ℝˢ) :=
  k.Live u ∧ x.val =ₐ[z.G.v] u

theorem κ_ok : UnitOf k q.κ q.kappa := by
  unfold κ; xrtrop only [q.tilt_ok]

theorem α_ok (i) : UnitOf k (q.α i) (q.alpha i) := by
  unfold α; xrtrop only [q.speed_ok i]

theorem r_ok (i) : UnitOf k (q.r i) (q.radius i) := by
  unfold r; xrtrop only [q.radius_ok i]

theorem p_ok (i) : UnitOf k (q.p i) (2 * q.alpha i * q.radius i) := by
  unfold p; xrtrop only [q.r_ok i,q.α_ok i]

def μ (i) := z.G.res (q.s i).mu
def ν (i) := z.G.res (q.s i).nu

theorem μ_ok (i) : UnitOf k (q.μ i) (q.s i).mu := by
  unfold μ; xrtrop only [q.good i]

theorem ν_ok (i) : UnitOf k (q.ν i) (q.s i).nu := by
  unfold ν; xrtrop only [q.good i]

def speeds : q.game.Speeds where
  κ := q.κ
  pos := by xrtrop only [q.κ_ok]
  small := by xrtrop only [q.κ_ok]
  live := by xrtrop only [q.κ_ok]
  α := q.α
  move i := by xrtrop only [q.α_ok i]

@[legal] theorem legal_s : Legal q.s := legal_all _
@[legal] theorem legal_group : Legal q.group := legal_all _
@[legal] theorem legal_wall : Legal q.wall := legal_all _
@[legal] theorem legal_radius : Legal q.radius := legal_all _
@[legal] theorem legal_alpha : Legal q.alpha := legal_all _
@[legal] theorem legal_bias : Legal q.bias := legal_all _
@[legal] theorem legal_α : Legal q.α := legal_all _
@[legal] theorem legal_r : Legal q.r := legal_all _
@[legal] theorem legal_p : Legal q.p := legal_all _
@[legal] theorem legal_μ : Legal q.μ := legal_all _
@[legal] theorem legal_ν : Legal q.ν := legal_all _

/-- Center tilt. -/
def H := q.game.total / 2

theorem H_sum : q.H = (∑ i, q.p i * q.ν i) / 2 := rfl

theorem H_ok : 0 ≤ q.H ∧ k.g.Mod q.H := by
  refine ⟨div_nonneg q.game.total_ok.1 (by cash), ?_⟩
  rw [H_sum]; vfocus_sum
  intro i; xrtrop only [q.p_ok i,q.ν_ok i]

/-- Clock as residue; truncated outside sweep. -/
def clock (t : ℝˢ) := z.G.res (min (2*q.A) (max (-2*q.A) t))

@[legal] theorem legal_clock : Legal q.clock :=
  Scale.legal_res_of_mod (by legal) (fun _ => by xtrop only [q.span_ok])

def tilt (t) := q.H - q.κ * q.clock t

@[legal] theorem legal_tilt : Legal q.tilt := by unfold tilt; legal

theorem clock_bound (t) :
    |q.clock t| ≤ 2*z.G.res q.A ∧ k.g.Mod (q.clock t) := by
  unfold clock; xrtrop only [q.span_ok]

theorem clock_eq {t} (h : |t| ≤ 2*q.A) : q.clock t = z.G.res t := by
  unfold clock; xrtrop only [q.span_ok,h]

theorem clock_approx {t} (h : |t| ≤ 2*q.A) : q.clock t =ₐ[z.G.v] t := by
  rw [q.clock_eq h]; xrtrop only [h,q.span_ok]

theorem clock_mono : Monotone q.clock := fun _ _ le => by
  unfold clock; xrtrop only [q.span_ok,le]

theorem tilt_anti : Antitone q.tilt := fun _ _ le =>
  sub_le_sub_left (mul_le_mul_of_nonneg_left (q.clock_mono le) q.speeds.pos.le) _

theorem tilt_width (t) : |q.tilt t - q.H| ≤ 2 * q.κ * z.G.res q.A := by
  unfold tilt; xrtrop only [q.clock_bound t,q.κ_ok]

theorem tilt_mod (t) : k.g.Mod (q.tilt t) := by
  unfold tilt; xrtrop only [q.H_ok,q.clock_bound t,q.κ_ok]

theorem tilt_f (t) : k.f.Mod (q.tilt t) := by xrtrop only [q.tilt_mod t]

theorem tilt_step {t} (h : Rail.In q.A t) :
    q.tilt t - q.tilt (t+q.dt) = q.ε * q.κ := by
  unfold tilt ε
  rw [q.clock_eq (by xtrop only [h]),
      q.clock_eq (by xtrop only [h,q.span_ok,q.dt_ok])]
  xrtrop only [h,q.span_ok,q.dt_ok]

/-- Output regularity bound. -/
def cap := (2 * q.κ * z.G.res q.A + 3*q.H).val

theorem cap_ok : 0 ≤ q.cap ∧ k.f.Mod q.cap := by
  unfold cap; xrtrop only [q.span_ok,q.κ_ok,q.H_ok]

theorem regular [Soundness]
    {g t Z} (w : q.game.Win g (q.tilt t) Z) : k.Regular q.cap Z := by
  refine (w.regular (q.tilt_f t)).mono ?_ q.cap_ok.2
  unfold cap; xrtrop only [q.tilt_width t,q.H_ok,show q.H = q.game.total/2 from rfl]

end Sweep

end OAI.NumberTheory.RankCircuits.SQ.Setup
