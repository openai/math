module

public import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Front
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PayMap
public import OAI.NumberTheory.Langlands.Degree.CourseIntegral
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PureAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Width
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PayRect
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Width asymptotic

For a live read we have a capacity germ with a late-time
linear asymptote. The deficit is exactly a sum of nonnegative
errors, giving nonnegativity and a uniform bound on integrated
rank deficiency.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure

open ArithmeticIntersections Arith _root_.MeasureTheory Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} [Compatible R]
variable {S : Seat R K} {P : S.Peeler} {C : R.Bundle}
variable {A L : Profile K.G} {B : S.Ink C}

/-! ### Setup -/

section


/-- Background assumptions for the basic asymptotic (without peeler). -/
structure World (S : Seat R K) : Prop extends S.Laws, S.Fitted where
  slope {A : Profile K.G} (hA : K.Regular A) {w} (hw : A.mass < w) :
    (S.t.T w).degree.upside ⊥ (S.l.kernel w A) A.moment ≤ 0

/-- Background with valid peeler. -/
structure Stage (P : S.Peeler) : Prop extends World S where
  peeler : P.Valid
  energy : EnergyBound K

/-- Input conditions for asymptotic. -/
structure Live (A : Profile K.G) (B : S.Ink C) : Prop extends World S where
  coef : C.Neutral
  regular : K.Regular A
  read : S.Read C A B
  finite : S.xi C A B ≠ ⊤

/-- Input conditions for full response proof. -/
structure Active (P : S.Peeler) (A : Profile K.G) (B : S.Ink C) : Prop
    extends Live A B, Stage P where
  carries {d e : ℝ} : A.mass < e → e ≤ d → P.Carries d e 0 (B d) (B e)

theorem Stage.active (h : Stage P) (hb : P.Drive C A B) : Active P A B where
  toStage := h
  coef := hb.neutral
  regular := hb.regular
  read := hb.read
  finite := hb.finite
  carries := hb.carries

variable {w : ℝ} {x y : S.Ecut C w}

abbrev level (B : S.Ink C) (w t : ℝ) : (S.ET C w).Cut :=
  (S.rise C B t w).ofDual

/-- Price of a finite-height cut. -/
def price (x : S.Ecut C w) : ℝ := (S.ht C w x).toReal

/-- Front deficit in real units. -/
def fee (A : Profile K.G) (B : S.Ink C) : ℝ :=
  (S.deficit C A B).toReal

/-- Finite height. -/
def Settled (x : S.Ecut C w) : Prop := (S.ET C w).degree.Paid x.ofDual

theorem Settled.paid (hx : Settled x) : (S.ET C w).degree.Paid x.ofDual := hx

theorem Settled.sup (hx : Settled x) (hy : Settled y) : Settled (x ⊔ y) :=
  hx.paid.inf hy

theorem Settled.inf (hx : Settled x) (hy : Settled y) : Settled (x ⊓ y) :=
  hx.paid.sup hy

theorem settled_iff : Settled x ↔ S.ht C w x ≠ ⊤ := by
  rw [ht, ne_eq, EReal.neg_eq_top_iff]
  rfl

theorem ht_ne_bot (x : S.Ecut C w) : S.ht C w x ≠ ⊥ := by
  rw [ht, ne_eq, EReal.neg_eq_bot_iff]
  exact (S.ET C w).degree.ne_top _

theorem Settled.coe (hx : Settled x) : (price x : EReal) = S.ht C w x :=
  EReal.coe_toReal (settled_iff.mp hx) (ht_ne_bot _)

theorem xi_ne_bot (A : Profile K.G) (B : S.Ink C) : S.xi C A B ≠ ⊥ := by
  unfold xi
  dsimp only
  rw [sub_eq_add_neg, EReal.add_ne_bot_iff]
  exact ⟨ht_ne_bot _, mt EReal.neg_eq_bot_iff.mp (EReal.coe_ne_top _)⟩

theorem gain_eq (x : S.Ecut C w) (t : ℝ) :
    (S.ET C w).degree.gain t x.ofDual = -price x + t * rk x.ofDual := by
  rw [Degree.gain, price, ht, EReal.toReal_neg_eq, neg_neg]
  rfl

theorem Settled.submod (hx : Settled x) (hy : Settled y) :
    price (x ⊔ y) + price (x ⊓ y) ≤ price x + price y := by
  have h : (S.ET C w).degree.gain 0 x.ofDual + (S.ET C w).degree.gain 0 y.ofDual ≤
      (S.ET C w).degree.gain 0 (x ⊓ y).ofDual + (S.ET C w).degree.gain 0 (x ⊔ y).ofDual :=
    (S.ET C w).degree.gain_sup_inf 0 hx hy
  simp only [gain_eq, zero_mul, add_zero] at h
  linarith only [h]

theorem Settled.clash (hx : Settled x) (hy : Settled y) :
    S.clash C w x y = ↑(price x + price y - price (x ⊔ y) - price (x ⊓ y)) := by
  rw [Seat.clash, EReal.coe_sub, EReal.coe_sub, EReal.coe_add,
    hx.coe, hy.coe, (hx.sup hy).coe, (hx.inf hy).coe]

theorem upside_early (hc : C.Neutral) (x : C.Cut) {t} (ht : t ≤ 0) :
    C.degree.upside ⊥ x t = 0 := by
  apply le_antisymm _ (C.degree.upside_nonneg _ C.degree.paid_bot bot_le)
  apply C.degree.upside_le C.degree.paid_bot bot_le
  intro y hy _ _
  rw [Degree.gain_bot, sub_zero, Degree.gain]
  apply add_nonpos _ (mul_nonpos_of_nonpos_of_nonneg ht (rk_nonneg y))
  rw [← EReal.coe_nonpos, C.degree.coe_of_ne_bot hy]
  exact hc.nonpos y

namespace World

variable (h : World S)
include h

theorem et (hc : C.Neutral) (hw : 0 ≤ w) : (S.ET C w).Neutral :=
  (h.phase.tape.neutral hw).tensor hc

theorem ht_nonneg (hc : C.Neutral) (hw : 0 ≤ w) (x : S.Ecut C w) :
    0 ≤ S.ht C w x := by
  rw [ht, EReal.neg_nonneg]
  exact (h.et hc hw).nonpos _

theorem price_nonneg (hc : C.Neutral) (hw : 0 ≤ w) (x : S.Ecut C w) :
    0 ≤ price x :=
  EReal.toReal_nonneg (h.ht_nonneg hc hw _)

theorem rk_top (C : R.Bundle) (hw : 0 ≤ w) :
    rk (⊤ : (S.ET C w).Cut) = w * C.rank :=
  (Sb.rk_top _).trans (h.rankET C hw)

theorem rk_kernel (hw : 0 ≤ w) (x : S.Ecut C w) :
    rk x.ofDual = w * C.rank - rk x := by
  change _ = _ - rk (OrderDual.toDual x.ofDual)
  rw [rk_toDual, Ranked.dualOffset_eq, rk_bot, zero_add, h.rk_top C hw, sub_sub_cancel]

theorem rk_slot_fit (C : R.Bundle) (hw : A.mass ≤ w) :
    rk (S.slot C w A) = A.mass * C.rank := by
  rw [h.rk_slot C (A.mass_nonneg.trans hw), min_eq_left hw]

theorem slot_paid (hc : C.Neutral) (ha : K.Regular A) (hw : A.mass < w) :
    Settled (S.slot C w A) := by
  rw [settled_iff, h.slot C hc A ha hw]
  exact EReal.coe_ne_top _

theorem price_slot (hc : C.Neutral) (ha : K.Regular A) (hw : A.mass < w) :
    price (S.slot C w A) =
      (K.energy A).toReal * C.rank + (w - A.mass) * A.moment * C.rank := by
  rw [price, h.slot C hc A ha hw, EReal.toReal_coe]

theorem kernel_deg (ha : K.Regular A) (hw : A.mass < w) :
    (S.t.T w).degree (S.l.kernel w A) =
      ↑(- (K.energy A).toReal - (w - A.mass) * A.moment) := by
  rw [Bundle.degree_apply, ← neg_add' _ _, EReal.coe_neg, EReal.coe_add,
    EReal.coe_ennreal_toReal ha.2, ← h.height A ha hw, neg_neg]

theorem kernel_paid (ha : K.Regular A) (hw : A.mass < w) :
    (S.t.T w).degree.Paid (S.l.kernel w A) := by
  rw [Degree.Paid, h.kernel_deg ha hw]
  exact EReal.coe_ne_bot _

theorem kernel_put (ha : K.Regular A) (hw : A.mass < w) :
    (S.t.T w).degree.downside ⊥ (S.l.kernel w A) A.moment ≤ (K.energy A).toReal := by
  rw [Degree.downside_eq_upside, Degree.gain_bot, add_zero, Degree.gain,
    h.kernel_deg ha hw, EReal.toReal_coe, h.rank_fit hw.le]
  linarith only [h.slope ha hw]

theorem slot_put (hc : C.Neutral) (ha : K.Regular A) (hw : A.mass < w) :
    (S.ET C w).degree.downside ⊥ (S.slot C w A).ofDual A.moment ≤
      C.rank * (K.energy A).toReal := by
  have hd : C.degree.downside ⊥ ⊤ 0 = 0 := by
    rw [Degree.downside_eq_upside, upside_early hc _ le_rfl, Degree.gain_bot,
      Degree.gain, Bundle.degree_apply, Bundle.d_top, hc.deg, EReal.toReal_coe]
    ring
  have k := Bundle.downside_tensor (h.kernel_paid ha hw) C.degree.paid_top A.moment 0
  rw [Sb.tensor_top, add_zero, hd, mul_zero, add_zero, Sb.rk_top] at k
  exact k.trans (mul_le_mul_of_nonneg_left (h.kernel_put ha hw) (R.rank_nonneg _))

theorem live (hc : C.Neutral) (ha : K.Regular A) (hb : S.Read C A B)
    (hw : A.mass < w) (hx : Settled (B w)) : Live A B := by
  refine ⟨h, hc, ha, hb, fun ht => settled_iff.mp hx ?_⟩
  rw [h.affine C hc ha hb hw, ht, EReal.top_add_coe]

end World

namespace Live

variable (h : Live A B)
include h

theorem paid (hw : A.mass < w) : Settled (B w) := by
  rw [settled_iff, h.affine C h.coef h.regular h.read hw]
  exact EReal.add_ne_top h.finite (EReal.coe_ne_top _)

theorem coe_xi : ((S.xi C A B).toReal : EReal) = S.xi C A B :=
  EReal.coe_toReal h.finite (xi_ne_bot _ _)

theorem price_read (hw : A.mass < w) :
    price (B w) = (S.xi C A B).toReal + w * (S.occ C A B).moment := by
  rw [← EReal.coe_eq_coe_iff, (h.paid hw).coe,
    h.affine C h.coef h.regular h.read hw, EReal.coe_add, h.coe_xi]

theorem deficit_eq : S.deficit C A B =
    ↑((S.xi C A B).toReal + A.moment * (S.occ C A B).mass) := by
  rw [EReal.coe_add, h.coe_xi]
  rfl

theorem fee_eq : fee A B =
    (S.xi C A B).toReal + A.moment * (S.occ C A B).mass := by
  rw [fee, h.deficit_eq, EReal.toReal_coe]

theorem coe_fee : (fee A B : EReal) = S.deficit C A B := by
  rw [h.fee_eq, h.deficit_eq]

theorem tendsto_price :
    Tendsto (fun w => price (B w) / w) atTop (𝓝 (S.occ C A B).moment) := by
  have hl : Tendsto (fun w => (S.xi C A B).toReal / w + (S.occ C A B).moment)
      atTop (𝓝 (0 + (S.occ C A B).moment)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add_const _
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop A.mass] with w hw
  rw [h.price_read hw, add_div, mul_div_cancel_left₀ _ (A.mass_nonneg.trans_lt hw).ne']

end Live

/-! ### Width propagation -/

variable {u v : ℝ} {p q : Nat.Primes}

section
omit [Compatible R]

theorem integral_radix (S : Seat R K) (C : R.Bundle) (p : Nat.Primes) (v w : ℝ) :
    (S.ET C v).Integral (S.ET C w) (S.radixG C p v w) :=
  (Bundle.integral_map ..).tensor C.integral_aid

theorem gap_rad (p : Nat.Primes) (v : ℝ) (x y : S.Ecut C w) :
    gap (S.rad C p v w x) (S.rad C p v w y) ≤ gap x y := by
  rw [rad, rad, gap_toDual, show gap x y = gap y.ofDual x.ofDual from gap_toDual x.ofDual y.ofDual]
  exact Mor.gap_pull ..

theorem continuous_rad (S : Seat R K) (C : R.Bundle) (p : Nat.Primes) (v w : ℝ) :
    Continuous (S.rad C p v w) := (S.radixG C p v w).continuous_pull

end

namespace World

open Combinatorics.Langlands

variable (h : World S)
include h

theorem rad_trans (hp : p ∈ S.t.uses) (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ w)
    (x : S.Ecut C w) :
    S.rad C p u v (S.rad C p v w x) = S.rad C p u w x := by
  have e : S.t.radTG p u v ≫ₐ S.t.radTG p v w = S.t.radTG p u w := by
    rw [Tape.radTG, Tape.radTG, Bundle.map_seq_map, h.phase.tape.radT_trans hp hu hv hw]
  change OrderDual.toDual (((tRight C.gen).map _).pull (((tRight C.gen).map _).pull _)) = _
  rw [← Mor.seq_pull, ← AF.map_seq, e]
  rfl

theorem rad_square (hp : p ∈ S.t.uses) (hq : q ∈ S.t.uses) {v'}
    (hu : 0 ≤ u) (hv : u ≤ v) (hv' : u ≤ v') (hw : v - u = w - v') (x : S.Ecut C w) :
    S.rad C p u v (S.rad C q v w x) = S.rad C q u v' (S.rad C p v' w x) := by
  have e : S.t.radTG p u v ≫ₐ S.t.radTG q v w =
      S.t.radTG q u v' ≫ₐ S.t.radTG p v' w := by
    unfold Tape.radTG
    rw [Bundle.map_seq_map, Bundle.map_seq_map, h.phase.tape.radT_comm hp hq hu hv hv' hw]
  change OrderDual.toDual (((tRight C.gen).map _).pull (((tRight C.gen).map _).pull _)) = _
  rw [← Mor.seq_pull, ← AF.map_seq, e, AF.map_seq, Mor.seq_pull]
  rfl

theorem rad_cover (C : R.Bundle) (hp : p ∈ S.t.uses) (hq : q ∈ S.t.uses)
    (hne : p ≠ q) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u + v = w) :
    (S.radixG C p u w).range ⊔ (S.radixG C q v w).range = ⊤ := by
  have e : (S.t.radTG p u w).range ⊔ (S.t.radTG q v w).range = ⊤ := by
    rw [← bip.range_desc, Tape.radTG, Tape.radTG, ← Bundle.map_desc]
    exact (Bundle.map_isIso _ _ (h.phase.tape.twoPrime hp hq hne hu hv hw)).epic.range
  rw [radixG, radixG, Mor.range_tensor, Mor.range_tensor, ← Sb.sup_tensor,
    e, (Mor.IsIso.aid _).epic.range, Sb.top_tensor_top]

theorem pack (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u + v = w)
    {x : (S.ET C u).Cut} {y : (S.ET C v).Cut} {z : (S.ET C w).Cut}
    (hx : ∀ p ∈ S.t.uses, x ≤ (S.radixG C p u w).pull z)
    (hy : ∀ p ∈ S.t.uses, y ≤ (S.radixG C p v w).pull z) :
    rk x + rk y ≤ rk z := by
  obtain ⟨p, hp⟩ := h.usable
  obtain ⟨q, hq, hpq⟩ := exists_large_of_isSparse_compl h.phase.tape.sparse (logPrime p)
  have hne : p ≠ q := fun e => hpq.ne (congrArg logPrime e)
  have k : gap ⊤ z ≤ gap ⊤ x + gap ⊤ y := by
    rw [← h.rad_cover C hp hq hne hu hv hw]
    refine (gap_sup₂_left ..).trans ?_
    rw [← Mor.push_top, Mor.gap_gc, ← Mor.push_top, Mor.gap_gc]
    exact add_le_add (gap_anti_right (hx p hp) _) (gap_anti_right (hy q hq) _)
  subst w
  simp only [gap, top_inf_eq, h.rk_top C hu, h.rk_top C hv,
    h.rk_top C (add_nonneg hu hv)] at k
  linarith only [k]

end World
end

/-! ### Capacity rank profile -/

/-- Capacity and shortfall for a given kernel. -/
def cap (B : S.Ink C) (w t : ℝ) : ℝ :=
  (S.ET C w).degree.capacity (B w).ofDual t

def put (B : S.Ink C) (w t : ℝ) : ℝ :=
  (S.ET C w).degree.downside ⊥ (B w).ofDual t

def count (B : S.Ink C) (w t : ℝ) : ℝ := rk (level B w t)

/-- Rank deficiency. -/
def lag (B : S.Ink C) (w t : ℝ) : ℝ := w * S.kappa C B t - count B w t

/-- Normalized emitter-side rank. -/
def shade (B : S.Ink C) (t : ℝ) : ℝ := C.rank - S.kappa C B t

variable {p : Nat.Primes} {v w t : ℝ}

section
variable (B : S.Ink C) (w : ℝ)

theorem level_eq (t : ℝ) :
    level B w t = (S.ET C w).degree.course (B w).ofDual t := by
  rw [level, rise, dite_eq_left (inferInstance : Coherent R)]
  rfl

theorem level_le (t : ℝ) : level B w t ≤ (B w).ofDual := by
  rw [level_eq]
  exact Degree.course_le ..

theorem le_rise (t : ℝ) : B w ≤ S.rise C B t w :=
  level_le B w t

theorem level_paid (t : ℝ) : (S.ET C w).degree.Paid (level B w t) := by
  rw [level_eq]
  exact Degree.course_paid _ _ _

theorem rise_paid (t : ℝ) : Settled (S.rise C B t w) :=
  level_paid B w t

theorem price_rise (t : ℝ) :
    price (S.rise C B t w) = t * count B w t - cap B w t := by
  have h : (S.ET C w).degree.gain t (level B w t) = cap B w t := by
    rw [level_eq, Degree.gain_course]
    rfl
  rw [show (S.ET C w).degree.gain t (level B w t) =
    -price (S.rise C B t w) + t * count B w t from gain_eq ..] at h
  linarith only [h]

theorem price_test {x : S.Ecut C w} (hx : Settled x) (h : B w ≤ x) (t : ℝ) :
    t * rk x.ofDual - cap B w t ≤ price x := by
  have e : (S.ET C w).degree.gain t x.ofDual ≤ cap B w t :=
    Degree.gain_le_capacity _ t hx.paid h
  rw [gain_eq] at e
  linarith only [e]

theorem level_mono : Monotone (level B w) := by
  intro s t h
  rw [level_eq, level_eq]
  exact Degree.course_monotone _ _ h

theorem rise_anti : Antitone (fun t => S.rise C B t w) :=
  fun _ _ h => level_mono B w h

theorem count_mono : Monotone (count B w) :=
  fun _ _ h => rk_mono (level_mono B w h)

theorem count_left (t : ℝ) : Tendsto (count B w) (𝓝[<] t) (𝓝 (count B w t)) := by
  unfold count
  simp only [level_eq]
  exact Degree.tendsto_course_rk _ _ _

end

theorem level_mono_kernel {B' : S.Ink C} (h : B w ≤ B' w) (t : ℝ) :
    level B' w t ≤ level B w t := by
  rw [level_eq, level_eq]
  change (B' w).ofDual ≤ (B w).ofDual at h
  exact Degree.course_mono _ h _

theorem rise_mono {B' : S.Ink C} (h : B w ≤ B' w) (t : ℝ) :
    S.rise C B t w ≤ S.rise C B' t w :=
  level_mono_kernel h t

namespace World

variable (h : World S) (hc : C.Neutral) (hw : 0 ≤ w) (B : S.Ink C)
include h hc hw

theorem cap_early (ht : t ≤ 0) : cap B w t = 0 := by
  rw [cap, ← Degree.upside_bot]
  exact upside_early (h.et hc hw) _ ht

theorem count_early (ht : t ≤ 0) : count B w t = 0 := by
  have k := h.cap_early hc hw B ht
  rw [count, level_eq, le_bot_iff.mp
    ((S.ET C w).degree.course_le_cap t (S.ET C w).degree.paid_bot bot_le _), rk_bot]
  rw [Degree.gain_bot]
  exact k.le

theorem cap_integral (t : ℝ) : cap B w t = ∫ u in (0:ℝ)..t, count B w u := by
  simp only [count, level_eq]
  rw [← Degree.capacity_sub_eq_integral]
  change _ = cap B w t - cap B w 0
  rw [h.cap_early hc hw B le_rfl, sub_zero]

end World

namespace Live

variable (h : Live A B)
include h

theorem rad_level (hp : p ∈ S.t.uses) (hv : A.mass < v) (hw : v ≤ w) (t : ℝ) :
    level B v t ≤ (S.radixG C p v w).pull (level B w t) := by
  rw [level_eq, level_eq, ← Mor.push_le_iff]
  apply (integral_radix ..).course
  rw [Mor.push_le_iff, ← h.read.rad hp hv hw]
  exact le_rfl

theorem rad_rise (hp : p ∈ S.t.uses) (hv : A.mass < v) (hw : v ≤ w) (t : ℝ) :
    S.rad C p v w (S.rise C B t w) ≤ S.rise C B t v :=
  h.rad_level hp hv hw t

theorem germ : CapGerm A.mass C.rank (count B) (cap B) (S.kappa C B) where
  mass := A.mass_nonneg
  mono _ := count_mono B _
  left _ := count_left B _
  origin hw ht := h.count_early h.coef (A.mass_nonneg.trans hw.le) B ht
  nonneg _ _ := rk_nonneg _
  bounded hw _ := (rk_mono le_top).trans_eq (h.rk_top C (A.mass_nonneg.trans hw.le))
  capacity hw := h.cap_integral h.coef (A.mass_nonneg.trans hw.le) B
  superadd hu hv t := by
    have hu' := A.mass_nonneg.trans hu.le
    have hv' := A.mass_nonneg.trans hv.le
    exact h.pack hu' hv' rfl (fun _ hp => h.rad_level hp hu (le_add_of_nonneg_right hv') t)
      (fun _ hp => h.rad_level hp hv (le_add_of_nonneg_left hu') t)
  profile _ := rfl

theorem rk_read_kernel (hw : A.mass < w) :
    rk (B w).ofDual = w * C.rank - (S.occ C A B).mass := by
  rw [h.rk_kernel (A.mass_nonneg.trans hw.le), h.rk_read h.read hw]

private theorem spread (hw : A.mass < w) :
    gap (B w).ofDual (S.slot C w A).ofDual =
      A.mass * C.rank - (S.occ C A B).mass := by
  have hi : (S.slot C w A).ofDual ≤ (B w).ofDual := h.read.le_slot hw
  rw [gap, inf_eq_right.mpr hi, h.rk_read_kernel hw, h.rk_kernel (A.mass_nonneg.trans hw.le),
    h.rk_slot_fit C hw.le]
  ring

/-- The downside between the two kernels is nonincreasing
thanks to an integral radix surjection of slices. -/
private theorem put_part (hv : A.mass < v) (hw : v ≤ w) (t : ℝ) :
    (S.ET C w).degree.downside (S.slot C w A).ofDual (B w).ofDual t ≤
      (S.ET C v).degree.downside (S.slot C v A).ofDual (B v).ofDual t := by
  obtain ⟨p, hp⟩ := h.usable
  let f := S.radixG C p v w
  have hw' := hv.trans_le hw
  have hi : (S.slot C w A).ofDual ≤ (B w).ofDual := h.read.le_slot hw'
  have ef : f.pull (S.slot C w A).ofDual = (S.slot C v A).ofDual :=
    congrArg OrderDual.ofDual (h.rad_slot C hp (A.mass_nonneg.trans hv.le) hw A)
  refine (integral_radix S C p v w).downside_le
    (Mor.push_le_iff.mpr ef.ge) ?_ (h.read.le_slot hv)
    (h.paid hv).paid (h.paid hw').paid _
  refine eq_of_le_of_rk_ge (sup_le (Mor.push_le_iff.mpr ?_) hi) ?_
  · rw [← h.read.rad hp hv hw]; exact le_rfl
  · have e : gap (f.push (B v).ofDual) (S.slot C w A).ofDual =
        gap (B w).ofDual (S.slot C w A).ofDual := by
      rw [Mor.gap_gc, ef, h.spread hv, h.spread hw']
    rw [gap_eq, gap_eq, sup_eq_left.mpr hi, sub_left_inj] at e
    exact e.ge

private theorem put_bound (ht : A.moment ≤ t) :
    ∃ M, ∀ᶠ w in atTop, put B w t ≤ M := by
  obtain ⟨v, hv⟩ := exists_gt A.mass
  refine ⟨C.rank * (K.energy A).toReal + (S.ET C v).degree.downside
    (S.slot C v A).ofDual (B v).ofDual A.moment, ?_⟩
  filter_upwards [eventually_ge_atTop v] with w hw
  have hw' := hv.trans_le hw
  refine ((S.ET C w).degree.downside_antitone (h.paid hw').paid bot_le ht).trans ?_
  exact ((S.ET C w).degree.downside_split A.moment (h.slot_paid h.coef h.regular hw').paid
    bot_le (h.read.le_slot hw')).trans
      (add_le_add (h.slot_put h.coef h.regular hw') (h.put_part hv hw _))

theorem put_nonneg (hw : A.mass < w) (t : ℝ) : 0 ≤ put B w t :=
  Degree.downside_nonneg _ _ (h.paid hw).paid bot_le

private theorem budget (hw : A.mass < w) (t : ℝ) :
    put B w t = cap B w t - w * (C.rank*t - (S.occ C A B).moment) +
      fee A B + (t - A.moment) * (S.occ C A B).mass := by
  rw [put, Degree.downside_bot, gain_eq, h.price_read hw,
    h.rk_read_kernel hw, cap, h.fee_eq]
  ring

theorem front : Front C.rank A.moment (S.occ C A B).moment (S.kappa C B) := by
  apply h.germ.front A.moment_nonneg
  intro t ht
  let c := fee A B + (t - A.moment) * (S.occ C A B).mass
  obtain ⟨M, hM⟩ := h.put_bound ht
  refine ⟨M + |c|, ?_⟩
  filter_upwards [eventually_gt_atTop A.mass, hM] with w hw hw'
  rw [show cap B w t - w * _ = put B w t - c by rw [h.budget hw]; dsimp only [c]; ring]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (h.put_nonneg hw t)]
  exact add_le_add hw' le_rfl

theorem shade_nonneg (t : ℝ) : 0 ≤ shade B t := sub_nonneg.mpr (h.front.rank_le t)

theorem lag_nonneg (hw : A.mass < w) (t : ℝ) : 0 ≤ lag B w t :=
  sub_nonneg.mpr (h.germ.rank_le hw t)

theorem lag_tendsto (t : ℝ) :
    Tendsto (fun w => lag B w t / w) atTop (𝓝 0) := by
  have hl := (h.germ.tendsto_rank t).const_sub (S.kappa C B t)
  rw [sub_self] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  rw [lag, sub_div, mul_div_cancel_left₀ _ hw.ne']

theorem balance_late (hw : A.mass < w) (ht : A.moment ≤ t) :
    w * fluence (S.kappa C B) t - cap B w t + put B w t =
      fee A B + (t - A.moment) * (S.occ C A B).mass := by
  rw [h.budget hw t, h.front.late ht]
  ring

/-- Exact decomposition of front deficit, at any broad width. -/
theorem balance (hw : A.mass < w) :
    w * fluence (S.kappa C B) A.moment - cap B w A.moment +
      put B w A.moment = fee A B := by
  rw [h.balance_late hw le_rfl, sub_self, zero_mul, add_zero]

theorem loss_bound (hw : A.mass < w) (t : ℝ) :
    w * fluence (S.kappa C B) t - cap B w t ≤
      fee A B + max (t - A.moment) 0 * (S.occ C A B).mass := by
  rcases le_total t A.moment with ht|ht
  · rw [max_eq_right (sub_nonpos.mpr ht), zero_mul, add_zero, ← h.balance hw]
    exact (h.germ.error_mono hw ht).trans (le_add_of_nonneg_right (h.put_nonneg hw _))
  · rw [max_eq_left (sub_nonneg.mpr ht), ← h.balance_late hw ht]
    exact le_add_of_nonneg_right (h.put_nonneg hw _)

theorem fee_nonneg : 0 ≤ fee A B := by
  obtain ⟨w, hw⟩ := exists_gt A.mass
  rw [← h.balance hw]
  exact add_nonneg (sub_nonneg.mpr (h.germ.cap_le hw A.moment_nonneg)) (h.put_nonneg hw _)

theorem lag_integrable (w a b : ℝ) :
    IntervalIntegrable (lag B w) volume a b :=
  (h.front.mono.intervalIntegrable.const_mul w).sub (count_mono B w).intervalIntegrable

theorem integral_lag (hw : A.mass < w) :
    ∫ t in (0:ℝ)..A.moment, lag B w t = fee A B - put B w A.moment := by
  rw [← h.balance hw, add_sub_cancel_right]
  exact h.germ.integral_error hw _

end Live

/-- The basic deficit theorem. -/
theorem World.deficit (h : World S) (hc : C.Neutral) (ha : K.Regular A)
    (hb : S.Read C A B) : 0 ≤ S.deficit C A B := by
  by_cases hh : S.xi C A B = ⊤
  · rw [Seat.deficit, hh, EReal.top_add_coe]
    exact le_top
  have l : Live A B := ⟨h, hc, ha, hb, hh⟩
  rw [← l.coe_fee, EReal.coe_nonneg]
  exact l.fee_nonneg

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure
