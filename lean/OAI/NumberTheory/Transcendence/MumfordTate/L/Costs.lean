module

public import OAI.NumberTheory.Transcendence.Shared.Exponential
public import OAI.NumberTheory.Transcendence.MumfordTate.L.BlockGate
public import OAI.NumberTheory.Transcendence.Compiler.Slots.Spec

/-!
# Charges in compiling slots

Used in proving `Arch.Claim`, `Trigger.Claim` and `F.Sensor`. Here is
a guide to our quantitative bookkeeping. All logs natural.

* `B` is a complexity bound also used for lift bounds etc., chosen
  before any compilation parameters.
* `a` is the compiler slack, `A` its (larger) game-cost multiplier.
* `A²` is also the requested good precision. It gives `H`, a jet cost.
* `D` is an envelope height charge (per jet length in each slot).

A slot request (for terminal or bridge) is indexed by a `load` X ≥ 1.
The request asks for precision `K X` (times jet length), at rank
fraction `rho X`. These scale as X and 1/X respectively. Thus
`depthCost` — the cost in alphabets or bridge sensitivity — scales
as X^2000. It gives an alphabet-width threshold `threshold X`
for terminal operations (and their good sides); for bridges one
does **not** have to meet this threshold.

To use a request at a transfer step, we take the load at least

  inverse mass × inverse time allocated × length multiple.

Here jet lengths in the current gate may have been stretched by
different factors in different slots, up to the length multiple.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Real (exp)
open Compiler.Slots

lemma jetCost_mono : Monotone jetCost := Real.exp_monotone.iterate 100
lemma self_le_jetCost (x : ℝ) : x ≤ jetCost x := ExpTower.self_le x 100
lemma exp_le_jetCost (x : ℝ) : exp x ≤ jetCost x := ExpTower.exp_le x (by decide)

structure Costs where
  B : ℕ
  large : 100 ≤ B
  a : ℝ := ((B:ℝ)+1) * (Slot.factor B : ℝ) ^ (2*B)
  A : ℝ := exp (a ^ 1000)
  H : ℝ := jetCost (A ^ 2)
  a_eq : a = ((B:ℝ)+1) * (Slot.factor B : ℝ) ^ (2*B) := by rfl
  A_eq : A = exp (a ^ 1000) := by rfl
  H_eq : H = jetCost (A ^ 2) := by rfl

namespace Costs
variable (c : Costs)

lemma exists_of_large {B : ℕ} (h : 100 ≤ B) : ∃ c : Costs, c.B = B :=
  ⟨{ B, large := h }, rfl⟩

def D := c.H + 2 * c.H ^ 2 * c.H * c.B ^ 5 + 1
def P₀ := c.A * (c.A + c.B * c.D)
def loadUnit := c.P₀ + c.A * (1 + c.H) + 1 + c.H ^ 2
def K (X : ℝ) := c.loadUnit * X
def den := c.A ^ 2 * c.a
def rho (X : ℝ) := (1 / X) / c.den

/-- Log alphabet charge for a slot. -/
def burst (X : ℝ) := (c.H * c.K X * (X * c.den)) ^ 1000

/-- Adding slack also covers kernel-concatenation costs. -/
def threshold (X : ℝ) := max c.A (exp ((c.a + c.burst X) ^ 8))

/-- Price to transfer, and old-slot height bound for packing. -/
def price (X m : ℝ) := c.P₀ * X * m
def v (X m : ℝ) := c.H * (X * m)

def scale (k m N : ℕ) : Scale := ⟨c.a, c.A, k, m, N⟩

lemma two_le : 2 ≤ c.B := (by decide : 2 ≤ 100).trans c.large
lemma B_ge : 1 ≤ (c.B:ℝ) := by exact_mod_cast (by decide : 1 ≤ 100).trans c.large
lemma factor_ge : 1 ≤ (Slot.factor c.B : ℝ) :=
  Nat.one_le_cast.mpr (Slot.factor_pos _)

lemma covers {d : ℕ} (h : d ≤ 2*c.B) :
    (Slot.factor c.B : ℝ)^d ≤ c.a := by
  rw [c.a_eq]
  exact (pow_le_pow_right₀ c.factor_ge h).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity)))

lemma B_add : (c.B:ℝ) + 1 ≤ c.a := by
  rw [c.a_eq]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ c.factor_ge)

lemma factor_mul : (Slot.factor c.B : ℝ) * c.B ≤ c.a := by
  have hb := c.large
  rw [mul_comm, c.a_eq]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (le_self_pow₀ c.factor_ge (by omega)) (by positivity) (by positivity)

lemma factor_le : (Slot.factor c.B : ℝ) ≤ c.a :=
  (le_mul_of_one_le_right (by positivity) c.B_ge).trans c.factor_mul
lemma B_le : c.B ≤ c.a := (le_add_of_nonneg_right zero_le_one).trans c.B_add
lemma a_ge : 1 ≤ c.a := c.B_ge.trans c.B_le

lemma a_le : c.a ≤ c.A := by
  rw [c.A_eq]
  exact (le_self_pow₀ c.a_ge (by decide : (1000 : ℕ) ≠ 0)).trans
    (ExpTower.self_le_exp _)
lemma A_ge : 1 ≤ c.A := c.a_ge.trans c.a_le

lemma A_sq : c.A ≤ c.A ^ 2 := le_self_pow₀ c.A_ge (by decide)

lemma A_le : c.A ≤ c.H := by
  rw [c.H_eq]
  exact c.A_sq.trans (self_le_jetCost _)
lemma H_ge : 1 ≤ c.H := c.A_ge.trans c.A_le

lemma den_ge : 1 ≤ c.den := one_le_mul_of_one_le_of_one_le (one_le_pow₀ c.A_ge) c.a_ge

lemma a_pos : 0 < c.a := lt_of_lt_of_le zero_lt_one c.a_ge
lemma a_nonneg : 0 ≤ c.a := c.a_pos.le
lemma A_pos : 0 < c.A := lt_of_lt_of_le zero_lt_one c.A_ge
lemma A_nonneg : 0 ≤ c.A := c.A_pos.le
lemma H_pos : 0 < c.H := lt_of_lt_of_le zero_lt_one c.H_ge
lemma H_nonneg : 0 ≤ c.H := c.H_pos.le
lemma den_pos : 0 < c.den := lt_of_lt_of_le zero_lt_one c.den_ge
lemma den_nonneg : 0 ≤ c.den := c.den_pos.le

lemma D_pos : 0 < c.D := by have := c.H_pos; unfold D; positivity
lemma D_nonneg : 0 ≤ c.D := c.D_pos.le

lemma P₀_nonneg : 0 ≤ c.P₀ := by
  have := c.A_nonneg
  have := c.D_nonneg
  unfold P₀
  positivity

lemma sq_le_loadUnit : c.H ^ 2 ≤ c.loadUnit := by
  have := c.P₀_nonneg
  have := c.A_nonneg
  have := c.H_nonneg
  exact le_add_of_nonneg_left (by positivity)

lemma loadUnit_ge : 1 ≤ c.loadUnit :=
  (one_le_pow₀ c.H_ge).trans c.sq_le_loadUnit

variable {X : ℝ}

lemma sq_le_K (hX : 1 ≤ X) : c.H ^ 2 ≤ c.K X :=
  c.sq_le_loadUnit.trans (le_mul_of_one_le_right (zero_le_one.trans c.loadUnit_ge) hX)

lemma K_ge (hX : 1 ≤ X) : X ≤ c.K X :=
  le_mul_of_one_le_left (zero_le_one.trans hX) c.loadUnit_ge

lemma rho_pos (hX : 1 ≤ X) : 0 < c.rho X :=
  div_pos (one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hX)) c.den_pos

lemma rho_le (hX : 1 ≤ X) : c.rho X ≤ 1 :=
  (div_le_one c.den_pos).mpr ((one_div_le_one_div_of_le zero_lt_one hX).trans (by
    simpa using c.den_ge))

lemma burst_nonneg (X : ℝ) : 0 ≤ c.burst X :=
  (by decide : Even 1000).pow_nonneg _

lemma depthCost_eq (X : ℝ) : Slot.depthCost c.H (c.K X) (c.rho X) = c.burst X := by
  rw [Slot.depthCost, reach, ← pow_mul]
  rw [rho, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  rw [mul_assoc _ c.den X, mul_comm c.den]
  rfl

lemma burst_mul (X Y : ℝ) : c.burst (X * Y) = c.burst X * Y ^ 2000 := by
  unfold burst K
  rw [show 2000 = 2 * 1000 by rfl, pow_mul, ← mul_pow]
  congr 1
  ring

lemma le_threshold (X : ℝ) : c.A ≤ c.threshold X := le_max_left _ _

lemma k_pos {k : ℕ} (h : c.A ≤ k) : 0 < k :=
  Nat.one_le_cast.mp (c.A_ge.trans h)

lemma log_ge {k : ℕ} (hk : c.threshold X ≤ k) :
    (c.a + c.burst X)^8 ≤ Real.log k := by
  have := Real.log_le_log (Real.exp_pos _) ((le_max_right ..).trans hk)
  rwa [Real.log_exp] at this

lemma price_nonneg (hX : 1 ≤ X) (m : ℕ) : 0 ≤ c.price X m :=
  mul_nonneg (mul_nonneg c.P₀_nonneg (zero_le_one.trans hX)) (Nat.cast_nonneg _)

lemma v_nonneg (hX : 1 ≤ X) (m : ℕ) : 0 ≤ c.v X m :=
  mul_nonneg c.H_nonneg (mul_nonneg (zero_le_one.trans hX) (Nat.cast_nonneg _))

lemma prec_le (hX : 1 ≤ X) (k m N : ℕ) :
    (c.scale k m N).prec (c.v X m) (c.price X m) + m ≤ c.K X * m := by
  have h : (m:ℝ) ≤ X * m := le_mul_of_one_le_left (Nat.cast_nonneg _) hX
  calc
    _ = c.P₀ * X * m + c.A * (m + c.v X m) + m := rfl
    _ ≤ c.P₀ * X * m + c.A * (X * m + c.v X m) + X * m :=
      add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) c.A_nonneg)) h
    _ ≤ _ := by
      have hX' := zero_le_one.trans hX
      unfold v K loadUnit
      rw [add_mul (c.P₀ + _ + 1), add_mul ((c.P₀ + _ + 1) * X)]
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
      ring

lemma fee_nonneg (k m N b h s : ℕ) : 0 ≤ (c.scale k m N).fee b h s := by
  unfold Scale.fee
  exact div_nonneg (by positivity) c.A_nonneg

lemma rank_nonneg (k m N b h : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (c.scale k m N).rank b h z := by
  unfold Scale.rank Scale.mass
  positivity

/-- A load X at a step from t to t' charging length multiple M and
inverse mass r. -/
structure Step (M t t' r X : ℝ) : Prop where
  zero : 0 ≤ t
  le : t ≤ t'
  one : t' ≤ 1
  length : 1 ≤ M
  mass : 1 ≤ r
  pos : 0 ≤ X
  pays : M * r ≤ (t' - t) * X

namespace Step

variable {M t t' r : ℝ} (h : Step M t t' r X)
include h

lemma covers : M ≤ (t'-t) * X :=
  (le_mul_of_one_le_right (zero_le_one.trans h.length) h.mass).trans h.pays

lemma M_le : M ≤ X :=
  h.covers.trans (mul_le_of_le_one_left h.pos ((sub_le_self _ h.zero).trans h.one))

lemma ge : 1 ≤ X := h.length.trans h.M_le

lemma advance : 1 / X ≤ t' - t :=
  (div_le_iff₀ (lt_of_lt_of_le zero_lt_one h.ge)).mpr (h.length.trans h.covers)

lemma rank {f : ℝ} (hf : 0 ≤ f) :
    (1+t) * f + (1/X) * f ≤ (1+t') * f := by
  rw [← add_mul, add_assoc]
  gcongr
  exact le_sub_iff_add_le'.mp h.advance

lemma transfer (m : ℕ) :
    c.A * (c.A * m + (c.B * c.D * (M*m))) ≤
      (t'-t) * (c.price X m * (1 / r)) := by
  have hM : M ≤ ((t'-t)*X)/r := (le_div_iff₀ (lt_of_lt_of_le zero_lt_one h.mass)).mpr h.pays
  calc
    _ ≤ c.A * (c.A * (M*m) + (c.B * c.D * (M*m))) := by
      have := c.A_nonneg
      gcongr
      exact le_mul_of_one_le_left (by positivity) h.length
    _ = c.P₀ * M * m := by unfold P₀; ring
    _ ≤ c.P₀ * (((t'-t)*X)/r) * m := by have := c.P₀_nonneg; gcongr
    _ = _ := by unfold price; ring

end Step

lemma half {M t t' r : ℝ} (hM : 1 ≤ M) (ht : 0 ≤ t)
    (ht' : t' ≤ 1) (h : 1/2 ≤ t'-t) (hr : 1 ≤ r) (hr' : r ≤ c.B) :
    Step M t t' r ((2*c.B) * M) := by
  have hm := zero_le_one.trans hM
  refine ⟨ht, by linarith only [h], ht', hM, hr, by positivity, ?_⟩
  calc
    _ ≤ M * c.B := mul_le_mul_of_nonneg_left hr' hm
    _ = (1/2) * ((2*c.B)*M) := by ring
    _ ≤ _ := by gcongr

/-- Schedule for a March with t bridges and one terminal step.
Clock value with j bridges remaining. -/
def clock (t j : ℕ) : ℝ := 1/2 - j / (2*((t:ℝ)+1))

lemma clock_zero (t : ℕ) : clock t 0 = 1/2 := by simp [clock]

lemma clock_le (t j : ℕ) : clock t j ≤ 1 :=
  le_trans (sub_le_self _ (by positivity)) (by norm_num)

lemma clock_nonneg {t j : ℕ} (h : j ≤ t) : 0 ≤ clock t j := by
  rw [clock, sub_nonneg, div_le_iff₀ (by positivity)]
  linarith only [show (j:ℝ) ≤ t from Nat.cast_le.mpr h]

lemma clock_step {t j : ℕ} {r : ℝ} (h : j+1 ≤ t) (hr : 1 ≤ r) :
    Step 1 (clock t (j+1)) (clock t j) r (2 * (((t:ℝ)+1) * r)) := by
  have e : clock t j - clock t (j+1) = 1 / (2*((t:ℝ)+1)) := by
    unfold clock
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have h0 := zero_le_one.trans hr
  refine ⟨clock_nonneg h, sub_nonneg.mp (by rw [e]; positivity), clock_le t j,
    le_rfl, hr, by positivity, ?_⟩
  rw [e]
  exact le_of_eq (by field_simp)

/-! ### Sensitivity and elementary bound for March -/

/-- A sufficient cost for the archimedean protocol obstruction. -/
def minimum := max (c.threshold (2 * c.B)) (c.burst 2)

lemma threshold_le_minimum : c.threshold (2*c.B) ≤ c.minimum :=
  le_max_left ..

lemma radius {cost : ℝ} (h : c.minimum ≤ cost) (q t : ℕ) (r : ℝ) :
    let X := 2*(((t:ℝ)+1)*r)
    Arch.radius 2000 cost q t r ≤ Slot.driftBound c.H (c.K X) (c.rho X) q := by
  simp only [Arch.radius, Slot.driftBound, c.depthCost_eq, c.burst_mul 2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_monotone
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans h) ((by decide : Even 2000).pow_nonneg _))

lemma driftBound_le_one (X : ℝ) (q : ℕ) :
    Slot.driftBound c.H (c.K X) (c.rho X) q ≤ 1 := by
  rw [Slot.driftBound, c.depthCost_eq, div_le_one (by positivity)]
  exact le_trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (c.burst_nonneg _)))
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

open ExpBound (nat_const const)

lemma elementary : ExpBound (fun c : Costs => c.B) minimum := by
  let f := fun c : Costs => (c.B:ℝ)
  have b := ExpBound.self_nat Costs.B
  have fac : ExpBound f (fun c => Slot.factor c.B) :=
    (nat_const 2).nat_pow (b.nat_pow_const 200)
  have a : ExpBound f a := by
    simp_rw [funext a_eq]
    exact (b.add (const _)).mul (fac.pow ((nat_const _).nat_mul b))
  have A : ExpBound f A := by
    rw [funext A_eq]
    exact (a.pow_const _).exp
  have H : ExpBound f H := by
    rw [funext H_eq]
    exact (A.pow_const _).tower _
  have D : ExpBound f D :=
    (H.add ((((const _).mul (H.pow_const _)).mul H).mul (b.pow_const _))).add (const _)
  have P : ExpBound f P₀ := A.mul (A.add (b.mul D))
  have u : ExpBound f loadUnit :=
    ((P.add (A.mul ((const _).add H))).add (const _)).add (H.pow_const _)
  have d : ExpBound f den := (A.pow_const _).mul a
  have burst {X : Costs → ℝ} (h : ExpBound f X) :
      ExpBound f (fun c => c.burst (X c)) :=
    ((H.mul (u.mul h)).mul (h.mul d)).pow_const _
  have threshold {X : Costs → ℝ} (h : ExpBound f X) :
      ExpBound f (fun c => c.threshold (X c)) :=
    A.max ((a.add (burst h)).pow_const _).exp
  exact (threshold ((const _).mul b)).max (burst (const _))

lemma allowance :
    ∃ h : ℕ, ∀ (B : ℕ) (a : ℝ), 100 ≤ B → 1 ≤ a →
      ∃ c : Costs, B ≤ c.B ∧ a ≤ c.B ∧ c.minimum ≤ exp^[h] (2 + B + a) := by
  obtain ⟨h, hh⟩ := elementary.bound (fun _ => Nat.cast_nonneg _)
  refine ⟨h, fun B a hb ha => ?_⟩
  obtain ⟨c, e⟩ := exists_of_large (hb.trans (le_max_left B ⌈a⌉₊))
  refine ⟨c, ?_, ?_, (hh c).trans (Real.exp_monotone.iterate _ ?_)⟩ <;> rw [e]
  · exact le_max_left ..
  · exact (Nat.le_ceil a).trans (Nat.cast_le.mpr (le_max_right ..))
  · rw [Nat.cast_max]
    apply max_le <;> linarith [Nat.ceil_lt_add_one (zero_le_one.trans ha)]

/-! ### Compiler setup and footprints -/

open Filter
open Fintype (card)
variable {k b h s : ℕ}

/-- Sufficiently large m meet setup requirements; supply
an idle-sector count and bound. -/
lemma eventually_valid (hb : 0 < b) (hbh : h + b ≤ c.B)
    (hs : 0 < s) (hs' : s ≤ c.B) (hk : c.A ≤ k) :
    ∀ᶠ m : ℕ in atTop, ∀ N : ℕ, 0 < N → (N:ℝ) ≤ exp (c.a * m) →
      (c.scale k m N).Valid b h s := by
  filter_upwards [eventually_ge_atTop (k ^ ((b+h)*s+4))] with m hm N hN n
  refine ⟨hb, hs, ?_, ?_, (Nat.cast_le.mpr hs').trans c.B_le, ?_,
    c.A_eq.ge, c.A_eq.ge.trans hk, ?_, hN, n⟩
  · exact le_trans (Nat.cast_le.mpr ((Nat.le_add_left ..).trans hbh)) c.B_le
  · exact le_trans (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hbh)) c.B_le
  · exact le_trans (by exact_mod_cast c.large) c.B_le
  · simpa only [scale, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hm

/-- Growing-cover case. -/
lemma idle_mul (m : ℕ) {idle : ℕ} (hi : (idle:ℝ) ≤ exp ((c.B:ℝ)*m)) :
    ((idle*m:ℕ):ℝ) ≤ exp (c.a * m) := by
  rw [Nat.cast_mul]
  refine (mul_le_mul hi (ExpTower.self_le_exp _) (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← add_one_mul]
  exact Real.exp_monotone (mul_le_mul_of_nonneg_right c.B_add (Nat.cast_nonneg _))

/-- Fixed-level case: a product of idle counts. -/
lemma idle_prod {S : Type} [Fintype S] (hs : card S ≤ c.B) (f : S → ℕ) :
    ∀ᶠ m : ℕ in atTop, ((∏ i, (f i * m) : ℕ) : ℝ) ≤ exp (c.a * m) := by
  filter_upwards [eventually_all.mpr (fun i => eventually_ge_atTop (f i))]
    with m hm
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _ : S, exp m := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
      rw [Nat.cast_mul]
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm i)) (Nat.cast_nonneg _))
        (by rw [← sq]; exact ExpTower.sq_le_exp (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      exact Real.exp_monotone (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans c.B_le)
        (Nat.cast_nonneg _))

lemma cap_single (m idle : ℕ) (I Sh : Type) [Fintype I] [Fintype Sh]
    (hi : card I * card Sh ≤ c.B * idle * k ^ b) :
    (card (Slot.Key c.B × I) : ℝ) * card (Fin m × Sh) ≤
      (c.scale k m (idle*m)).cap b 1 := by
  have h : (card I:ℝ) * card Sh ≤ c.B * idle * (k:ℝ)^b := by exact_mod_cast hi
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_mul]
  simp only [Scale.cap, scale, Nat.cast_mul, mul_one]
  calc
    _ = Slot.factor c.B * ((card I:ℝ) * card Sh) * m := by ring
    _ ≤ Slot.factor c.B * (c.B * idle * (k:ℝ)^b) * m := by gcongr
    _ = (Slot.factor c.B * (c.B:ℝ)) * (idle * m) * (k:ℝ)^b := by ring
    _ ≤ _ := by gcongr; exact c.factor_mul

lemma cap_multi (m : ℕ) {S : Type} [Fintype S] [DecidableEq S] (hs : card S ≤ c.B)
    (I : Type) [Fintype I] (hi : card I ≤ k ^ (b * card S))
    (Z : S → Type) [∀ i, Fintype (Z i)] {N : ℕ} (hN : ∏ i, card (Z i) = N) :
    (card ((S → Slot.Key c.B) × I) : ℝ) * ∏ i, (card (Z i) : ℝ) ≤
      (c.scale k m N).cap b (card S) := by
  have h : (card I:ℝ) ≤ (k:ℝ)^(b * card S) := by exact_mod_cast hi
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, ← Nat.cast_prod, hN, mul_right_comm]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (c.covers (by omega : card S ≤ _)) (Nat.cast_nonneg _))
    h (Nat.cast_nonneg _) (mul_nonneg c.a_nonneg (Nat.cast_nonneg _))

lemma width_footprint (k : ℕ) {d : ℕ} (h : d ≤ 2*c.B) :
    ((Slot.factor c.B:ℝ) * k)^d ≤ c.a * (k:ℝ)^d := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (c.covers h) (by positivity)

variable {T F : Type} [Fintype T] [Fintype F] (dim : card F + card T ≤ c.B)
  (Sh : Type) [Fintype Sh]
include dim

lemma vol_le (k m N n : ℕ) :
    n * Slot.vol T F Sh c.B k ≤
      c.a * (c.scale k m N).mass (card T) (card F) (card (Fin n × Sh)) := by
  simp only [Slot.vol, Scale.mass, scale, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [← mul_assoc (n:ℝ), mul_left_comm c.a]
  exact mul_le_mul_of_nonneg_left (c.width_footprint k (by omega)) (by positivity)

lemma rank_share (hX : 1 ≤ X) (k m N n : ℕ) :
    c.rho X * n * Slot.vol T F Sh c.B k ≤
      1 / X * (c.scale k m N).rank (card T) (card F) (card (Fin n × Sh)) := by
  rw [mul_assoc, Scale.rank]
  refine (mul_le_mul_of_nonneg_left (c.vol_le dim Sh k m N n) (c.rho_pos hX).le).trans ?_
  apply le_of_eq
  rw [rho, den, ← div_div, ← mul_assoc, div_mul_cancel₀ _ c.a_pos.ne']
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  rfl

lemma rank_le (hX : 1 ≤ X) (k m N n : ℕ) :
    c.rho X * n * Slot.vol T F Sh c.B k ≤
      (c.scale k m N).rank (card T) (card F) (card (Fin n × Sh)) :=
  (c.rank_share dim Sh hX k m N n).trans (mul_le_of_le_one_left
    (c.rank_nonneg _ _ _ _ _ (Nat.cast_nonneg _))
    ((div_le_one (lt_of_lt_of_le zero_lt_one hX)).mpr hX))

end Costs
end OAI.NumberTheory.Transcendence.MumfordTate.L
