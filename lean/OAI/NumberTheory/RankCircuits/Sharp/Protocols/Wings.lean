module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Chest
public import OAI.NumberTheory.RankCircuits.Sharp.LP

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

attribute [scoped cash_rule rhs] Band.pos Band.lt Band.mu_pos Band.ell_pos

/-- One operating band. -/
structure Wing where
  b : Band
  m : ℕ
  L : ℕ
  a : ℝ
  scale : Encoder.Scale m L a
  fit : Encoder.Fit a b

variable (t : Wing)

/-- The high band. -/
def Wing.high := t.b.scale t.L
/-- Low price. -/
def Wing.p := t.a*t.b.mu
/-- High price. -/
def Wing.q := Encoder.rate t.m t.L t.a t.b

@[scoped cash_rule rhs]
theorem mL : (1:ℝ) ≤ t.m ∧ (t.m:ℝ) ≤ t.L ∧ (t.L:ℝ) ≤ 2*t.m := by
  have h := t.scale
  exact ⟨by exact_mod_cast h.pos,by exact_mod_cast h.lower,by exact_mod_cast h.upper⟩

@[scoped cash_rule rhs]
theorem Lm : (t.m:ℝ) ≤ t.L := (mL t).2.1

@[scoped cash_rule rhs]
theorem span : 0 < t.a ∧ t.a/2 ≤ t.b.a ∧ t.b.b ≤ 2*t.a ∧ t.b.b ≤ (17/10)*t.b.a :=
  ⟨t.scale.freq,t.fit.lower,t.fit.upper,t.fit.ratio⟩

instance : NeZero t.L := ⟨by lcash⟩


theorem band_ell (b : Band) : b.a * b.mu ≤ b.ell ∧ b.ell ≤ b.b * b.mu := by
  unfold Band.mu Band.ell
  constructor <;> lcash [b.a/b.b]

@[scoped cash_rule rhs]
theorem price : 0 < t.p ∧ t.p ≤ 2 ∧ t.p ≤ 2*t.b.ell ∧ t.b.ell ≤ 2*t.p := by
  have e : t.b.ell ≤ 1 := by
    unfold Band.ell; lcash only [span t]
  unfold Wing.p
  refine ⟨by lcash,?_,?_,?_⟩ <;>
    lcash only [span t,band_ell t.b,e]

@[scoped cash_rule rhs]
theorem rate : 0 < t.q ∧ t.q ≤ t.p := by
  change 0 < (t.m:ℝ) / t.L * t.p ∧ (t.m:ℝ) / t.L * t.p ≤ t.p
  constructor <;> lcash

namespace Wing

theorem q_eq : t.q = t.m / (t.L:ℝ) * t.p := rfl

theorem high_a : t.high.a = t.L * t.b.a := Band.a_scale _ (by lcash)

theorem high_b : t.high.b = t.L * t.b.b := Band.b_scale _ (by lcash)

theorem high_mu : t.high.mu = t.b.mu / t.L := Band.mu_scale _ (by lcash)

theorem high_ell : t.high.ell = t.b.ell := Band.ell_scale _ (by lcash)

theorem high_ratio : t.high.b ≤ 2*t.high.a := by
  rw [high_b,high_a]
  lcash only [span t]

theorem payment : t.a * (t.m * t.high.mu) = t.q := by rw [q_eq,p,high_mu]; ring

/-- Same band, unit-order wing. -/
def low : Wing :=
  ⟨t.b,1,1,t.a,⟨by decide,⟨0,rfl⟩,le_rfl,by decide,t.scale.freq⟩,t.fit⟩

theorem low_p : t.low.p = t.p := rfl
theorem low_q : t.low.q = t.p := by rw [q_eq,low_p]; simp [low]
theorem low_high : t.low.high = t.b := by simp [high,low]

end Wing

/-- Linear band expansion in price-width units. -/
structure Kite where
  base : Wing
  left : base.b.a = base.a
  short : base.b.b ≤ (3/2) * base.a
  r : ℝ
  small : 0 < r ∧ r ≤ base.p / 10000

variable (k : Kite)

theorem Kite.price : k.base.p ≤ 1 := by
  rw [Wing.p, Band.mu, k.left]
  lcash

@[scoped cash_rule rhs]
theorem spread : 0 < k.r ∧ k.r ≤ k.base.p / 10000 ∧ k.base.p ≤ 1 :=
  ⟨k.small.1,k.small.2,k.price⟩

namespace Kite

def drift (u : ℝ) := k.base.a * (k.r * min (max u 0) 2)

theorem slow (u) : 0 ≤ k.drift u ∧ k.drift u ≤ k.base.a / 1000 := by
  have h : 0 ≤ min (max u 0) 2 ∧ min (max u 0) 2 ≤ 2 := by
    constructor <;> cash
  unfold drift; generalize min (max u 0) 2 = y at *
  constructor <;> lcash only [h]

def band (u : ℝ) : Band :=
  ⟨k.base.a - k.drift u,k.base.b.b + k.drift u,
    by cash only [k.slow u], by cash only [k.slow u,k.left]⟩

/-- Wings indexed on the spread interval [0,2] (clamped). -/
def wing (u : ℝ) : Wing :=
  { k.base with
    b := k.band u
    fit := by
      constructor <;> dsimp only [band] <;> cash only [k.slow u,k.short] }

theorem endpoints (u) :
    (k.wing u).b.a = k.base.b.a - k.drift u ∧
    (k.wing u).b.b = k.base.b.b + k.drift u := ⟨by rw [k.left]; rfl,rfl⟩

theorem drift_eq {u} (h : u ∈ Set.Icc (0:ℝ) 2) :
    k.drift u = k.base.a * (k.r * u) := by
  rw [drift,max_eq_left h.1,min_eq_left h.2]

theorem start : k.wing 0 = k.base := by
  have e : k.band 0 = k.base.b := by
    ext <;> simp [band,k.left,drift]
  unfold wing
  apply Wing.mk.injEq .. |>.mpr
  simp [e]

theorem inside (u) : k.base.b ⊆ (k.wing u).b :=
  Band.subset_iff.mpr (by rw [(k.endpoints _).1,(k.endpoints _).2]
                          exact ⟨sub_le_self _ (k.slow u).1,le_add_of_nonneg_right (k.slow u).1⟩)

theorem high (u) : k.base.high ⊆ (k.wing u).high := by
  obtain ⟨l,r⟩ := Band.subset_iff.mp (k.inside u)
  rw [Band.subset_iff,Wing.high_a,Wing.high_b,Wing.high_a,Wing.high_b]
  exact ⟨mul_le_mul_of_nonneg_left l (by positivity),mul_le_mul_of_nonneg_left r (by positivity)⟩

theorem a (u) : (k.wing u).a = k.base.a := rfl
theorem m (u) : (k.wing u).m = k.base.m := rfl
theorem L (u) : (k.wing u).L = k.base.L := rfl

theorem gap {u v} (lo : 0 ≤ u) (mid : u ≤ v) (hi : v ≤ 2) :
    (k.wing v).b.a + (k.r*(v-u)) * k.base.a = (k.wing u).b.a ∧
    (k.wing u).b.b + (k.r*(v-u)) * k.base.a = (k.wing v).b.b := by
  rw [(k.endpoints v).1,(k.endpoints v).2,(k.endpoints u).1,(k.endpoints u).2,
    k.drift_eq ⟨lo.trans mid,hi⟩,k.drift_eq ⟨lo,mid.trans hi⟩]
  constructor <;> ring

private theorem tick {a x y d : ℝ} (p : 0 < a) (h : a/2 ≤ x)
    (e : x + d * a = y) (q : 0 ≤ d) :
    0 ≤ a * (x⁻¹-y⁻¹) ∧ a * (x⁻¹-y⁻¹) ≤ 4*d := by
  have xp : 0 < x := by cash
  have yp : 0 < y := by cash
  rw [inv_sub_inv xp.ne' yp.ne',show y-x=d*a by cash]
  constructor <;> lcash

theorem increase {u v} (lo : 0 ≤ u) (mid : u ≤ v) (hi : v ≤ 2) :
    0 ≤ (k.wing v).p - (k.wing u).p ∧
    (k.wing v).p - (k.wing u).p ≤ 8*k.r*(v-u) := by
  rw [Wing.p,Wing.p,k.a,k.a,Band.mu,Band.mu]
  obtain ⟨i,j⟩ := k.gap lo mid hi
  have p := k.base.scale.freq
  have q : 0 ≤ k.r * (v-u) := by cash only [mid]
  have l := tick p (k.wing v).fit.lower i q
  have r := tick p ((k.wing u).fit.lower.trans (k.wing u).b.lt.le) j q
  constructor <;> cash only [l,r]

theorem bounds {u} (h : u ∈ Set.Icc (0:ℝ) 2) :
    k.base.p ≤ (k.wing u).p ∧
    (k.wing u).p ≤ k.base.p + 16 * k.r := by
  have i := k.increase le_rfl h.1 h.2
  rw [k.start] at i
  constructor <;> cash only [i,h.2]

end Kite

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
