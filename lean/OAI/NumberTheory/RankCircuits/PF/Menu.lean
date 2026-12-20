module

public import OAI.NumberTheory.RankCircuits.PF.Rep
public import OAI.NumberTheory.RankCircuits.Mean

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PF

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor

variable {S : Scene} {K : Type} [Field K]

/-- On which coefficients/temperatures we test. -/
inductive Mode : {L : Type} → [Field L] →
    (K →+* L) → AbsoluteValue L ℝ → Bool → ℝ → Prop where
| cold (σ : Arch K) : Mode σ (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
| arch (σ : Arch K) (k : ℝ) (hk : 0 < k) : Mode σ (NormedField.toAbsoluteValue ℂ) false k
| fin {p : Nat.Primes} (σ : FinEmb K p) (k : ℝ) (hk : 0 < k) :
    Mode σ (NormedField.toAbsoluteValue (Cp p)) true k

/-- One round: layout of fixed legs, nonzero tensor with
integral entries. -/
structure Round (D K : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout D X
  tensor : X → K
  nonzero : tensor ≠ 0
  integral : ∀ x, IsIntegral ℤ (tensor x)

attribute [instance] Round.finite

variable {D : Type}

def Round.cost {L : Type} [Field L] (σ : K →+* L) {v : AbsoluteValue L ℝ}
    {na : Bool} {k : ℝ} (r : Round D K) (x : D → S.Site) (i : State S v na k) : ℝ :=
  i.price.real (r.lay.map x) (σ ∘ r.tensor)

/-- A card of the menu. Rate, score (possibly temperature-dependent),
nonnegative bill, test tensors at fixed legs/sites. The bill bounds
scaled log magnitudes at infinity. Log formats have bounded growth,
with off-core legs bounded in size independently of temperature. -/
structure Card (S : Scene) (K : Type) [Field K] where
  D : Type
  [finite : Finite D]
  round : ℕ → Round D K
  site : D → S.Site
  rate : ℝ
  score : ℕ → ℝ
  bill : ℝ
  pos : 0 < rate
  nonneg : 0 ≤ bill
  arch : ∀ᶠ t in atTop, ∀ (σ : Arch K) (x),
    ‖σ ((round t).tensor x)‖ ≤ Real.exp (t * (bill / rate))
  format : ∃ C, ∀ᶠ t in atTop, Real.log (Nat.card (round t).X) ≤ C * Real.log t
  leg (d : D) (hd : site d ∉ range S.core) :
    ∃ C, ∀ᶠ t in atTop, Real.log (Nat.card ((round t).lay.Leg d)) ≤ C
  upper {L : Type} [Field L] (σ : K →+* L) {v : AbsoluteValue L ℝ}
    {na : Bool} {k} (h : Mode σ v na k) (P : Rep S v na k) :
    ∃ C, ∀ᶠ i in P.f, score i.t + rate * (round i.t).cost σ site i ≤ C

attribute [instance] Card.finite

variable {L : Type} [Field L] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}

def Card.play (c : Card S K) (σ : K →+* L) (i : State S v na k) : ℝ :=
  c.score i.t + c.rate * (c.round i.t).cost σ c.site i

/-- A menu with a fixed floor. -/
structure Menu (S : Scene) (K : Type) [Field K] where
  I : Type
  [finite : Finite I]
  floor : ℝ
  card : I → Card S K

attribute [instance] Menu.finite

namespace Menu

variable (m : Menu S K) (σ : K →+* L)

def action (i : State S v na k) : Option m.I → ℝ :=
  fun a => Option.elim a m.floor (fun a => (m.card a).play σ i)

def play (i : State S v na k) : ℝ :=
  ⨆ a, m.action σ i a

lemma le_play (i : State S v na k) (a) : m.action σ i a ≤ m.play σ i :=
  le_ciSup (finite_range _).bddAbove _

lemma floor_le (i : State S v na k) : m.floor ≤ m.play σ i :=
  m.le_play σ i none

lemma card_le (i : State S v na k) (a) : (m.card a).play σ i ≤ m.play σ i :=
  m.le_play σ i (some a)

lemma play_le (i : State S v na k) {b} (h : m.floor ≤ b)
    (ha : ∀ a, (m.card a).play σ i ≤ b) :
    m.play σ i ≤ b :=
  ciSup_le (by rintro (_|a); exact h; exact ha _)

/-- Representative value (at a valid mode). -/
def eval (P : Rep S v na k) : ℝ :=
  limUnder P.f (m.play σ)

lemma tendsto (P : Rep S v na k) (h : Mode σ v na k) :
    Tendsto (m.play σ) P.f (𝓝 (m.eval σ P)) := by
  choose C hC using fun a => (m.card a).upper σ h P
  obtain ⟨b,hb⟩ := (finite_range C).bddAbove
  have he : ∀ᶠ i in P.f, m.play σ i ∈ Icc m.floor (max m.floor b) := by
    filter_upwards [eventually_all.mpr hC] with i hi
    exact ⟨m.floor_le σ i, m.play_le σ i (le_max_left ..) fun a =>
      (hi a).trans ((hb (mem_range_self _)).trans (le_max_right ..))⟩
  obtain ⟨x,hx,hx'⟩ := isCompact_Icc.ultrafilter_le_nhds
    (P.u.map (m.play σ)) (le_principal_iff.mpr he)
  exact tendsto_nhds_limUnder ⟨x,hx'⟩

lemma bounded (h : Mode σ v na k) : Mean.Bounded (m.eval σ : Rep S v na k → ℝ) := by
  obtain ⟨b,hb⟩ := ((Rep.range_compact fun P => m.tendsto σ P h).image continuous_abs).bddAbove
  exact ⟨b, fun P => hb (mem_image_of_mem _ (mem_range_self P))⟩

end Menu

lemma Mode.zoom {σ : K →+* L} (h : Mode σ v na k) {r : ℝ} (hr : 0 < r) :
    Mode σ v na (k / r) := by
  cases h with
  | cold => rw [zero_div]; exact .cold _
  | arch _ _ hk => exact .arch _ _ (div_pos hk hr)
  | fin _ _ hk => exact .fin _ _ (div_pos hk hr)

lemma Round.zoom_cost (x : Round D K) (σ : K →+* L)
    (sites : D → S.Site) (i : State S v na k)
    (r : ℝ) (hr : 0 < r) (k' : ℝ) (e : k' = k / r) :
    x.cost σ sites (i.zoom r hr k' e) = r⁻¹ * x.cost σ (fun d => r • sites d) i := by
  rw [cost, State.zoom_real, cost, ← Layout.map_comp]; rfl

/-- Pay a multiple of the bill back to this card. -/
def Card.pay (r : ℝ) (c : Card S K) : Card S K :=
  { c with
    score := fun t => c.score t + r*c.bill
    upper := by
      intro L i σ v na k h P
      obtain ⟨b,hb⟩ := c.upper σ h P
      refine ⟨b+r*c.bill, ?_⟩
      filter_upwards [hb] with j hj
      rw [add_right_comm]
      exact add_le_add_left hj _ }

/-- Pay bills. -/
def Menu.pay (r : ℝ) (m : Menu S K) : Menu S K :=
  { m with card := fun a => (m.card a).pay r }

/-- Scale sites and adjust rates and bills. -/
def Card.scale (r : ℝ) (hr : 0 < r) (c : Card S K) : Card S K :=
  { c with
    site := fun d => r • c.site d
    rate := c.rate / r
    bill := c.bill / r
    pos := div_pos c.pos hr
    nonneg := div_nonneg c.nonneg hr.le
    arch := by
      simpa only [div_div_div_cancel_right₀ hr.ne'] using c.arch
    leg := fun d h => c.leg d (by
      rintro ⟨x,hx⟩
      exact h ⟨_, (hx ▸ Scene.smul_core hr.le x).symm⟩)
    upper := by
      intro L l σ v na k h P
      obtain ⟨b,hb⟩ := c.upper σ (h.zoom hr) (P.zoom r hr _ rfl)
      rw [Rep.zoom_f, eventually_map] at hb
      refine ⟨b, ?_⟩
      simpa only [State.zoom_t, Round.zoom_cost, ← mul_assoc, ← div_eq_mul_inv]
        using hb }

/-- Scale sites and adjust rates and bills. -/
def Menu.scale (r : ℝ) (hr : 0 < r) (m : Menu S K) : Menu S K :=
  { m with card := fun a => (m.card a).scale r hr }

/-- Product formula means. -/
structure Means (S : Scene) (K : Type) [Field K] where
  σ₀ : Arch K
  cold : Mean (Cold S)
  hot (v : FinPlace K) : Mean (Hot S v.1 1)
  warm (σ : Arch K) : Mean (Warm S 1)

def Means.c (M : Means S K) (m : Menu S K) := M.cold.avg (m.eval M.σ₀)
def Means.f (M : Means S K) (m : Menu S K) (v : FinPlace K) := (M.hot v).avg (m.eval v.2)
def Means.a (M : Means S K) (m : Menu S K) (σ : Arch K) := (M.warm σ).avg (m.eval σ)

/-- Low-pass menu product formula, with archimedean prices also.
* Finite expectations are no larger than cold.
* Archimedean expectations are no larger than cold after paying
  back the archimedean bill of each card.
* Summed expectations dominate cold (unmodified test).
* Homogeneous cold expectation under positive dilations. -/
structure Formula (S : Scene) (K : Type) [Field K] [NumberField K] extends Means S K where
  fin (m : Menu S K) (v : FinPlace K) : toMeans.f m v ≤ toMeans.c m
  arch (m : Menu S K) (σ : Arch K) : toMeans.a m σ ≤ toMeans.c (m.pay 1)
  pf (m : Menu S K) (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (toMeans.c m - toMeans.f m v) ≤ ∑ σ, (toMeans.a m σ - toMeans.c m)
  scale (m : Menu S K) (r : ℝ) (hr : 0 < r) :
    toMeans.c (m.scale r hr) = toMeans.c m

end OAI.NumberTheory.RankCircuits.PF
