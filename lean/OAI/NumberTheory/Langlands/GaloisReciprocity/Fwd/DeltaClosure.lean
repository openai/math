module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.DeltaAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.ForwardTheory
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Probe.ProbeBasic
import Mathlib.Tactic.LinearCombination

/-!
# Closing the probe theory

In dense arithmetic on valid prime places. Uses the excess inequality of P1.
-/

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {A A' : R.Bundle} {L : ℝ}
  {P : PrimePlaces R} {U : Set Nat.Primes}

namespace Delta

private theorem exchange [R.Excess] (f : Mor A.obj A'.obj)
    {x : A.Cut} {y : A'.Cut} (hx : A.Rational x) (hy : A'.Rational y) :
    0 ≤ (A'.d ((A.map A' f).push x ⊔ y)).toReal +
      (A.d (x ⊓ (A.map A' f).pull y)).toReal - (A.d x).toReal - (A'.d y).toReal := by
  have := Arith.Excess.defect_torsion f hx hy
  rw [← Arith.Excess.deg_defect f hx hy]
  exact R.deg_nonneg _

private theorem top (h : A.Neutral) : (A.d ⊤).toReal = 0 := by simp [h.deg]

private theorem nonpos (h : A.Neutral) (x : A.Cut) : (A.d x).toReal ≤ 0 :=
  EReal.toReal_nonpos (h.nonpos x)

private theorem price (q : Probe L) (i) (x : A.Cut) :
    ((q.schedule A).tariff i).price x = rk x - (A.d x).toReal / q.beta i := rfl

private theorem tariff [LengthComplete R.G] [R.Excess] (q : Probe L) (h : A.Neutral) (i) :
    ((q.schedule A).tariff i).Regular where
  top := A.rational_top
  price_top := by rw [price, top h, zero_div, sub_zero]
  sup {x y} hx hy := (show A.Rational x from hx).sup (show A.Rational y from hy)
  inf {x y} hx hy := (show A.Rational x from hx).inf (show A.Rational y from hy)
  rk_le {x} _ := by
    rw [price]
    linear_combination (div_nonpos_of_nonpos_of_nonneg (nonpos h x) (q.beta_pos i).le)
  submod {x y} hx hy := by
    simp only [price]
    have hs := exchange (A := A) (A' := A) (aid _) (x := x) (y := y) hx hy
    rw [Arith.Bundle.map_aid, Mor.aid_push, Mor.aid_pull] at hs
    linear_combination div_nonneg hs (q.beta_pos i).le + rk_sup_add_rk_inf x y

variable {q : Probe L}

/-- Within each horizon the price tends to rank on rational cuts. -/
private theorem approx [R.IsDense] (v : q.Valid) (k) (x : A.Cut) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in (q.innerU : Filter ℤ), ∃ y, A.Rational y ∧ rdist x y ≤ ε ∧
      ((q.schedule A).tariff (k,n)).price y ≤ rk x + ε := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (A.dense x) ε hε
  rw [dist_eq_rdist] at hd
  have lt : rk y < rk x + ε := by
    linarith [(abs_le.mp (abs_rk_sub_le_rdist x y)).1]
  have ht : Tendsto (fun n => ((q.schedule A).tariff (k,n)).price y) q.innerU (𝓝 (rk y)) := by
    conv_rhs => rw [← sub_zero (rk y)]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ((q.beta_atTop k).mono_left v.large))
  filter_upwards [ht.eventually (ge_mem_nhds lt)] with n hn using ⟨y, hy, hd.le, hn⟩

section
variable [LengthComplete R.G] [R.Excess] [R.IsDense]

private theorem invoice (v : q.Valid) (h : A.Neutral) (k) (x : A.Cut) (r : ℝ) (hr : 1 ≤ r) :
    Tendsto (fun n => ((q.schedule A).tariff (k, n)).invoice r x) q.innerU (𝓝 (rk x)) := by
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun n => hb.trans_le
    (((tariff q h _).rk_le_pay hr x).trans ((tariff q h _).pay_le_invoice hr₀ x)), ?_⟩
  intro b hb
  obtain ⟨ε, he, he'⟩ := exists_between (div_pos (sub_pos.mpr hb) (show 0 < 1 + r by positivity))
  rw [lt_div_iff₀ (by positivity)] at he'
  filter_upwards [approx v k x ε he] with n hn
  obtain ⟨y, hy, hd, hp⟩ := hn
  refine ((tariff q h _).invoice_le hr₀ x (y := y) hy).trans_lt ?_
  linear_combination he' + hp + mul_le_mul_of_nonneg_left hd hr₀

private theorem regular (v : q.Valid) (h : A.Neutral) : (q.schedule A).Regular where
  reg := .of_forall (tariff q h)
  mass := (v.mass.eventually (ge_mem_nhds zero_lt_one)).mono fun i hi =>
    ⟨(q.high i).mass_pos, hi⟩
  low x ε he := by
    refine Probe.eventually (.of_forall fun k => ?_)
    filter_upwards [approx v k x (min ε (ε * (q.ref k).mass))
      (lt_min he (mul_pos he (q.ref k).mass_pos))] with n hn
    obtain ⟨y, hy, hd, hp⟩ := hn
    refine ⟨y, hy, ?_, hp.trans (by gcongr; exact min_le_left ..)⟩
    change _ ≤ ε * (q.high _).mass
    rw [q.mass_eq]
    exact hd.trans (min_le_right ..)
end

private theorem cheap (v : q.Valid) (x : Probe.Index → A.Cut) (b : ℝ)
    (hr : Tendsto (fun i => rk (x i)) q.flt (𝓝 0)) (hx : q.Affordable A x b) :
    (q.schedule A).Cheap x b := by
  intro ε he
  filter_upwards [hx (ε/3) (by positivity), v.mass.eventually (ge_mem_nhds zero_lt_one),
    hr.eventually (ge_mem_nhds (show 0 < ε/3 by positivity))] with i hi hm hr
  obtain ⟨y, hd, hp⟩ := hi
  rw [dist_eq_rdist] at hd
  have hy : A.Rational y := by
    refine Arith.Bundle.d_ne_bot.mp fun h => ?_
    rw [Paid, h, EReal.neg_bot] at hp
    exact (EReal.coe_lt_top _).not_ge hp
  refine ⟨y, hy, hd.trans (mul_le_mul_of_nonneg_right (by linarith) (q.high i).mass_pos.le), ?_⟩
  have hy' : -((A.d y).toReal / q.beta i) ≤ b + ε/3 := by
    rw [← neg_div, div_le_iff₀ (q.beta_pos i), hy.d_eq, EReal.toReal_coe]
    rwa [Paid, hy.d_eq, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hp
  rw [price]
  linarith [(abs_le.mp (abs_rk_sub_le_rdist (x i) y)).1,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ ε/3 by positivity)]

private theorem projects [LengthComplete R.G] [R.Excess] [R.IsDense] (v : q.Valid)
    (h : A.Neutral) (h' : A'.Neutral)
    {f : Mor A.gen A'.gen} (hi : A.Integral A' f) (he : f.Epic) :
    Projects f.push f.pull (q.schedule A) (q.schedule A') where
  onto := he.push_pull
  pull x y := by rw [sup_comm, f.pull_sup_push, sup_comm]
  rank y := by
    have hc := (len R.G).sb_pull f y
    rw [he.range, inf_top_eq, add_comm] at hc
    rw [Mor.pull_bot]
    exact hc
  ultra := rfl
  mass := rfl
  source := regular v h
  target := regular v h'
  respects := by
    obtain ⟨f, rfl⟩ := hi
    refine .of_forall fun i => ⟨fun x hx => ?_, fun y hy => ?_⟩
    · change A.Rational x at hx
      refine ⟨hx.push .., ?_⟩
      have hm := exchange f hx A'.rational_bot
      rw [sup_bot_eq, A'.d_bot, EReal.toReal_zero] at hm
      have : (A.d x).toReal ≤ (A'.d ((A.map A' f).push x)).toReal := by
        linarith [nonpos h (x ⊓ (A.map A' f).pull ⊥)]
      rw [price, price]
      linear_combination div_le_div_of_nonneg_right this (q.beta_pos i).le
    · change A'.Rational y at hy
      refine ⟨hy.pull .., ?_⟩
      have hm := exchange f A.rational_top hy
      rw [top h, top_inf_eq] at hm
      have : (A'.d y).toReal ≤ (A.d ((A.map A' f).pull y)).toReal := by
        linarith [nonpos h' ((A.map A' f).push ⊤ ⊔ y)]
      rw [price, price]
      linear_combination div_le_div_of_nonneg_right this (q.beta_pos i).le

section Places
variable (hp : P.ValidOn U) (q : Probe L) (A : R.Bundle)
  (i : Probe.Index) (s : Finset Nat.Primes) (d : Nat.Primes → ℝ)
  (hs : ∀ p ∈ s, p ∈ U ∧ 0 < d p)

include hp in
private theorem one_rk {p} (hm : p ∈ U) {r : ℝ} (hr : 0 < r) (x : A.Cut) :
    rk (P.sp p 0 r A x) = r * rk x := by
  have := hp.spec hm
  have h := (P.spec p).deg_sp 0 r A x
  rw [hp.weight hm, one_mul, Arith.width, sub_zero, max_eq_left hr.le] at h
  exact h

include hp hs

private theorem strict (x y : A.Cut)
    (h : ∀ p ∈ s, P.sp p 0 (d p) A x ≤ P.sp p 0 (d p) A y) :
    (sample q P A i s d).overlap x y = (sample q P A i s d).total * rk x := by
  simp only [sample, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p hm => ?_
  rw [inf_eq_left.mpr (h p hm)]
  exact one_rk hp A (hs p hm).1 (hs p hm).2 x

private theorem lower (x y : A.Cut) :
    (sample q P A i s d).total * rk (x ⊓ y) ≤ (sample q P A i s d).overlap x y := by
  simp only [sample, div_mul_eq_mul_div, Finset.sum_mul]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hm => ?_) (q.beta_pos i).le
  have := hp.spec (hs p hm).1
  have m := (P.spec p).sp_mono 0 (d p) A
  rw [← one_rk hp A (hs p hm).1 (hs p hm).2]
  exact rk_mono (le_inf (m inf_le_left) (m inf_le_right))

private theorem left (x x' y : A.Cut) :
    (sample q P A i s d).overlap x y ≤ (sample q P A i s d).overlap x' y +
      (sample q P A i s d).total * gap x x' := by
  simp only [sample, div_mul_eq_mul_div, Finset.sum_mul, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hm => ?_) (q.beta_pos i).le
  have := hp.spec (hs p hm).1
  let f := P.sp p 0 (d p) A
  have m : Monotone f := (P.spec p).sp_mono 0 (d p) A
  rw [gap, mul_sub, ← one_rk hp A (hs p hm).1 (hs p hm).2,
    ← one_rk hp A (hs p hm).1 (hs p hm).2]
  change rk (f x ⊓ f y) ≤ rk (f x' ⊓ f y) + (rk (f x) - rk (f (x ⊓ x')))
  have l : (f x ⊓ f y) ⊔ f (x ⊓ x') ≤ f x := sup_le inf_le_left (m inf_le_left)
  have r : (f x ⊓ f y) ⊓ f (x ⊓ x') ≤ f x' ⊓ f y :=
    le_inf (inf_le_right.trans (m inf_le_right)) (inf_le_left.trans inf_le_right)
  linarith [rk_mono l, rk_mono r, rk_sup_add_rk_inf (f x ⊓ f y) (f (x ⊓ x'))]

private theorem shadow {u x : A.Cut} (h : u ≤ x) (y : A.Cut) :
    (sample q P A i s d).overlap u y ≤ (sample q P A i s d).overlap x y -
      (sample q P A i s d).total * rk (x ⊓ y) + (sample q P A i s d).overlap u (x ⊓ y) := by
  simp only [sample, div_mul_eq_mul_div, Finset.sum_mul, ← add_div, ← sub_div,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hm => ?_) (q.beta_pos i).le
  have := hp.spec (hs p hm).1
  let f := P.sp p 0 (d p) A
  have m : Monotone f := (P.spec p).sp_mono 0 (d p) A
  rw [← one_rk hp A (hs p hm).1 (hs p hm).2]
  change rk (f u ⊓ f y) ≤ rk (f x ⊓ f y) - rk (f (x ⊓ y)) + rk (f u ⊓ f (x ⊓ y))
  have l : (f u ⊓ f y) ⊔ f (x ⊓ y) ≤ f x ⊓ f y :=
    sup_le (inf_le_inf (m h) le_rfl) (le_inf (m inf_le_left) (m inf_le_right))
  have r : (f u ⊓ f y) ⊓ f (x ⊓ y) ≤ f u ⊓ f (x ⊓ y) :=
    inf_le_inf inf_le_left le_rfl
  linarith [rk_mono l, rk_mono r, rk_sup_add_rk_inf (f u ⊓ f y) (f (x ⊓ y))]

private theorem sample_good [LengthComplete R.G] [R.Excess] :
    (sample q P A i s d).Good ((q.schedule A).tariff i) where
  nonneg := div_nonneg (Finset.sum_nonneg fun p hm => (hs p hm).2.le) (q.beta_pos i).le
  lower := lower hp q A i s d hs
  left := left hp q A i s d hs
  shadow := shadow hp q A i s d hs
  right x y y' := by
    rw [overlap_comm _ _ _ _ _ _ x y, overlap_comm _ _ _ _ _ _ x y']
    exact left hp q A i s d hs y y' x
  bonus {x y} hx hy := by
    change A.Rational x at hx
    change A.Rational y at hy
    have : ∀ p : s, (P.spec p).Good := fun p => hp.spec (hs p p.property).1
    have pair : Pairwise (fun p p' : s => (P.place p).Coprime (P.place p')) :=
      fun {p p'} hn => hp.coprime (hs p p.property).1 (hs p' p'.property).1
        (fun e => hn (Subtype.ext e))
    have h := Arith.sum_weight_mul_excess_le pair (fun p => P.spec p)
      s.attach (fun _ => 0) (fun p => d p) hx hy
    have e :
        (∑ p ∈ s.attach, (P.place p).weight * (P.spec p).excess 0 (d p) A x y) =
        (∑ p ∈ s, R.deg (P.sp p 0 (d p) A x ⊓ P.sp p 0 (d p) A y).obj) -
          (∑ p ∈ s, d p) * rk (x ⊓ y) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Arith.Specialization.excess, Arith.width, sub_zero,
        max_eq_left (hs p p.property).2.le, Arith.Place.len, hp.weight (hs p p.property).1,
        one_mul, div_one]
      rfl
    rw [e] at h
    simp only [price, sample]
    linear_combination div_le_div_of_nonneg_right h (q.beta_pos i).le + rk_sup_add_rk_inf x y

end Places

private theorem credit [LengthComplete R.G] [R.IsDense] [R.Excess] (v : q.Valid)
    (hp : P.ValidOn U) (h : A.Neutral) :
    Credit q P U A where
  tariff := tariff q h
  reg := regular v h
  cheap := cheap v
  invoice := invoice v h
  samples i s d hs := sample_good hp q A i s d hs
  strict := strict hp q A

end Delta

/-- Probe payment theory for valid places on a horizon. -/
public theorem Probe.Valid.theory [LengthComplete R.G] [R.IsDense] [R.Excess]
    {q : Probe L} (v : q.Valid) (hu : Horizon U) (hp : P.ValidOn U) :
    q.Theory P U :=
  Delta.theory_of_credit v hu (fun _ => Delta.credit v hp)
    (fun h h' _ => Delta.projects v h h')

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
