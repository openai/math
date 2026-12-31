module

public import OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Params
public import Mathlib.Tactic.DeriveFintype

/-!
# Zero weight: Layout

Bands H and L are primary, in the main experiment. Auxiliary:
D sells in main; X for relay in main; B is a bridge.
Y and Z are relays in forward and reverse transfers.
The three axis types correspond to the three relay bands X, Y, Z.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit

open Set

set_option backward.isDefEq.respectTransparency.types false in
inductive Tag
| H | L | D | X | Y | Z | B
deriving Fintype, DecidableEq

set_option backward.isDefEq.respectTransparency.types false in
inductive Bar
| x | y | z
deriving Fintype, DecidableEq

def Bar.tag : Bar → Tag
| .x => .X
| .y => .Y
| .z => .Z

variable {P : Type} {i : Input P} (u : Kit i)

/-- The temperature table is important for the slope inequalities. -/
def τ : Tag → ℝ
| .H | .L => 1
| .D => 1+2*u.e
| .X => 1+u.e
| .Y => 1-2*u.e
| .Z => 1-6*u.e
| .B => 1-4*u.e

def side : Tag → Side
| .H => .high
| _ => .low

def lo : Tag → ℝ
| .H => 4
| .Z => 10
| .B => 19
| _ => 1

def top : Tag → ℝ
| .H => 5
| .L => 1+u.e
| .Z => 18
| .B => 20
| _ => 16

def target : Tag → ℝ
| .H => 1
| .L => 1/u.e
| _ => u.e^3

def band (r : Tag) : Band :=
  ⟨side r, lo r, u.top r, u.target r, fun _ => u.τ r⟩

def R := u.e^3/u.s.T

def bar (b : Bar) (p : P) : Temp :=
  ⟨u.τ b.tag, u.R * u.s.B (u.q p)⟩

def g : Layout i Tag Bar :=
  ⟨u.s, u.D, u.band, fun b => ⟨.low, u.bar b⟩⟩

abbrev span (r : Tag) : Set ℝ :=
  Ico (lo r) (u.top r)

/-- Sufficient band wallet. -/
def buy (r : Tag) (_ : ℝ) := u.J * u.target r
def buyAxis (_ : Bar) (p : P) := u.ν p * (u.J * u.e^3)

variable {u}

namespace Good

variable (h : u.Good)
include h

lemma ep : 0 < u.e := h.small.1
lemma eu : u.e < 1/100 := h.small.2
lemma eo : u.e < 1 := h.eu.trans (by norm_num)
lemma kp : 0 < u.k := one_pos.trans_le h.k.1
lemma dp : 0 < u.d := one_pos.trans_le h.d.1
lemma bp : 0 < u.b := one_pos.trans_le h.b.1
lemma Kp : 0 < u.K := one_pos.trans h.K
lemma Jp : 0 < u.J := h.Kp.trans h.J
lemma Tpos : 0 < u.s.T := h.hs.T_pos
lemma Rp : 0 < u.R := div_pos (pow_pos h.ep _) h.Tpos
lemma νp (p : P) : 0 < u.ν p :=
  div_pos (mul_pos (h.hi.len_pos p) (u.s.B_pos _)) h.hs.L_pos

lemma τ_range (r : Tag) : u.τ r ∈ Ioc 0 (1+2*u.e) := by
  cases r <;> constructor <;> dsimp only [τ] <;> linarith only [h.ep,h.eu]

lemma τ_ok (r : Tag) : u.τ r ∈ Ioc 0 2 :=
  ⟨(h.τ_range r).1, (h.τ_range r).2.trans (by linarith only [h.eu])⟩

lemma target_low (r : Tag) : u.e^3 ≤ u.target r := by
  have h1 : u.e^3 ≤ 1 := pow_le_one₀ h.ep.le h.eo.le
  cases r
  · exact h1
  · exact h1.trans ((le_div_iff₀ h.ep).mpr (by simpa using h.eo.le))
  all_goals rfl

lemma target_pos (r : Tag) : 0 < u.target r :=
  (pow_pos h.ep _).trans_le (h.target_low r)

lemma band_ok (r : Tag) : (u.band r).Good u.s := by
  refine ⟨?_, ?_, ?_, ?_, h.target_pos _, fun _ _ => h.τ_ok _⟩
  · cases r <;> norm_num [band, lo]
  · cases r <;> norm_num [band, lo, top, h.ep]
  · cases r <;> dsimp [band, lo]
    all_goals first | exact u.s.align_one | exact_mod_cast u.s.align_nat 4 |
      exact_mod_cast u.s.align_nat 10 | exact_mod_cast u.s.align_nat 19
  · cases r <;> dsimp [band, top]
    · exact_mod_cast u.s.align_nat 5
    · exact h.align
    · exact_mod_cast u.s.align_nat 16
    · exact_mod_cast u.s.align_nat 16
    · exact_mod_cast u.s.align_nat 16
    · exact_mod_cast u.s.align_nat 18
    · exact_mod_cast u.s.align_nat 20

lemma layout : u.g.Good := by
  refine ⟨h.hs, h.band_ok, ?_, fun _ _ => rfl, h.ready.small, .L, rfl, ?_⟩
  · exact fun b _ _ => ⟨h.τ_ok b.tag, mul_pos h.Rp (u.s.B_pos _)⟩
  · simpa [g, band, lo, τ] using h.ready.seed

lemma buy_ok (r : Tag) (x : ℝ) : u.K * u.g.bandCap r ≤ u.buy r x := by
  change u.K * ((1 + u.s.B 1) * i.stretch u.s.Δ * u.target r) ≤ u.J * _
  rw [h.ε, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h.cap) (h.target_pos _).le
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith only [h.fast]) (h.hi.stretch_pos _).le) h.Kp.le

lemma buyAxis_ok (b : Bar) (p : P) : u.K * u.g.axisCap b p ≤ u.buyAxis b p := by
  trans u.ν p * (u.K * u.e^3)
  · apply le_of_eq
    change u.K * (i.len p * (u.s.T / u.s.L) * (u.R * u.s.B (u.q p))) =
      (i.len p * u.s.B (u.q p) / u.s.L) * _
    unfold R
    have := h.Tpos
    field_simp
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.J.le (pow_nonneg h.ep.le _)) (h.νp _).le

lemma win (he : Earn u.g (1+10*u.e) (Cool.cost u.k u.e) u.buy u.buyAxis) : Win u.g := by
  refine ⟨h.layout, _, _, _, ?_, h.ready.margin, h.ready.charge, he.relax le_rfl
    (fun r x _ => h.buy_ok r x) (fun b p _ => h.buyAxis_ok b p)⟩
  linarith only [h.ep]

end Good

/-! ## Local capacities -/

variable (u)

def d₀ (p : P) := u.s.B (u.q p) / u.s.T^2
def d₁ (p : P) := u.d₀ p / u.e

def W (p : P) := u.R * u.s.B (u.q p)
def m (p : P) := u.e * u.W p / 16

def Room (p : P) (s w : ℝ) : Prop := u.W p / 2 ≤ s*w

variable {u}

namespace Good

variable (h : u.Good)
include h

lemma d₀p (p : P) : 0 < u.d₀ p :=
  div_pos (u.s.B_pos _) (pow_pos h.Tpos _)

lemma d₁p (p : P) : 0 < u.d₁ p := div_pos (h.d₀p _) h.ep

lemma Wp (p : P) : 0 < u.W p := mul_pos h.Rp (u.s.B_pos _)

lemma demand (p : P) (ω : ℝ) : u.g.D p (u.ν p) ω = u.d₀ p / ω := by
  have := h.hs.L_pos
  have := h.hi.len_pos p
  change _ / (ω * i.len p * u.s.L * (u.s.T / u.s.L)^2) = _
  change (i.len p * u.s.B (u.q p) / u.s.L) / _ = _
  unfold d₀
  field_simp

lemma capacity (p : P) : 2*u.F*(1+u.r p)*u.d₁ p ≤ u.m p := by
  refine (mul_le_mul_of_nonneg_right (h.T p) (h.d₁p _).le).trans (le_of_eq ?_)
  unfold d₁ d₀ m W R
  have := h.ep
  have := h.Tpos
  field_simp

lemma capacity' (p : P) : 4 * u.d₁ p ≤ u.m p := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (h.d₁p _).le) (h.capacity p)
  nlinarith only [h.F, h.r_nonneg p]

lemma S_big {x : ℝ} (hx : 1 ≤ x) : 100 ≤ u.s.S x := by
  apply le_trans _ (h.hs.S_mono.monotone hx)
  have : u.s.B 1 < 1/100 := h.fast.trans_lt h.eu
  nlinarith only [this, u.s.S_pos 1, u.s.SB 1]

variable {r : Tag} {core : Bool} {x : ℝ} {t : Temp}

omit h in lemma valid_τ (v : u.g.Valid r core x t) : t.τ ∈ Icc 0 (u.τ r) := by
  obtain ⟨_, -, -, hτ, -⟩ := v.thermal
  exact hτ

omit h in lemma plateau (v : u.g.Valid r true x t) : t.τ = u.τ r := by
  obtain ⟨_, -, -, -, hτ⟩ := v.thermal
  exact hτ rfl

lemma wle (v : u.g.Valid r core x t) :
    u.target r / u.s.T * u.s.B x ≤ t.W := by
  rw [u.s.B_eq]
  have := h.Tpos
  have := u.s.S_pos x
  field_simp
  exact v.weights.1

lemma Rweight (v : u.g.Valid r core x t) :
    u.R * u.s.B x ≤ t.W :=
  le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (h.target_low _) h.Tpos.le) (u.s.B_pos _).le) (h.wle v)

variable {p : P} {s w d : ℝ}

lemma room (v : u.g.Valid r core x t) (a : ℝ)
    (hx : x ≤ a + u.q p) (hs : u.s.S a / 2 ≤ s) : u.Room p s t.W := by
  have sa := u.s.S_pos a
  calc u.W p / 2
      = u.s.S a / 2 * (u.R * u.s.B (a+u.q p)) := by
        rw [Scale.B_add, u.s.B_eq a]
        unfold W; field_simp
    _ ≤ s * t.W := by
        have h1 := mul_le_mul_of_nonneg_left (h.hs.B_anti.antitone hx) h.Rp.le
        exact mul_le_mul hs (h1.trans (h.Rweight v)) (mul_nonneg h.Rp.le (u.s.B_pos _).le)
          (le_trans (by positivity) hs)

lemma axis_room (b : Bar) (p : P) (hs : 1 ≤ s) : u.Room p s (u.bar b p).W :=
  (half_le_self (h.Wp _).le).trans (le_mul_of_one_le_left (h.Wp _).le hs)

private lemma spare (hw : u.W p / 4 ≤ s*w) (hd : u.e/2 ≤ d) :
    u.m p ≤ s*w*d := by
  have := h.ep
  have := h.Wp p
  calc u.m p ≤ u.W p / 4 * (u.e/2) := by
        unfold m
        nlinarith only [mul_pos h.ep (h.Wp p)]
    _ ≤ s*w*d := mul_le_mul hw hd (by positivity) (le_trans (by positivity) hw)

lemma safe (hw : u.Room p s w) (hd : u.e/2 ≤ d) : u.m p ≤ s*w*d :=
  h.spare (le_trans (by linarith only [h.Wp p]) hw) hd

lemma safe' (hs : 0 < s) (hw : u.Room p s w) (hd : u.e/2*s ≤ d) : u.m p ≤ w*d := by
  refine (h.safe hw ((le_div_iff₀ hs).mpr hd)).trans (le_of_eq ?_)
  field_simp

lemma relay_safe {a b : Temp} (hs : 0 < s) (ha : u.Room p s a.W) (hb : u.Room p s b.W)
    (hd : u.e/2 ≤ d) : u.m p ≤ s * relay a b * d := by
  have := h.Wp p
  have hz : 0 < u.W p/2/s := by positivity
  have hl := le_relay a b hz ((div_le_iff₀' hs).mpr ha) ((div_le_iff₀' hs).mpr hb)
  refine h.spare ((div_le_iff₀' hs).mp ?_) hd
  apply le_trans _ hl
  exact le_of_eq (by ring)

end Good

end OAI.NumberTheory.Langlands.BlochKato.Test.Cool.Kit
