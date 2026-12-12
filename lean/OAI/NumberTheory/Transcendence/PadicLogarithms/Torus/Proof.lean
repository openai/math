module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec
import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Certification

/-!
# Torus world theorem

This file completes the construction by allocating scales, with
generous slack in the exponential factors. The order is:

* fix the logarithm and representation background
* complexity `s` sufficiently large
* fix interpolation scale `k` and level `n`
* lower-order bit scale `ℓ` sufficiently large.

For fixed `s, k, n`, all bit budgets in the construction are linear
in `ℓ` (up to rounding); the register degree, level, and payload
are fixed when we invoke continuity of the evaluators. Linear growth
rather than merely polynomial growth matters e.g. when `ℓ` must include
variable coefficient heights.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Filter
open Real (exp log)

/-! ### Budgeting helpers -/

structure Ladder (c : Config) : Prop where
  hs : 1000 ≤ (c.s:ℝ)
  hg : 2 ≤ c.goodPrec

def root (s : ℕ) := Real.sqrt (Real.sqrt s)

def rung (s a : ℕ) := exp ((root s)^a)

namespace Ladder

variable {c : Config}

def E (_l : Ladder c) := rung c.s

variable (l : Ladder c)

theorem four (a : ℕ) : l.E (4*a) = exp ((c.s:ℝ)^a) := by
  rw [E, rung, pow_mul]
  have : (root c.s)^4 = (c.s:ℝ) := by
    rw [root, show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [this]


include l

theorem g_one : 1 ≤ c.goodPrec := one_le_two.trans l.hg
theorem g_pos : 0 < c.goodPrec := zero_lt_one.trans_le l.g_one

theorem exp_s : exp c.s = l.E 4 := by simpa using (l.four 1).symm

theorem big : 2 ≤ root c.s := by
  refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ((le_trans ?_ l.hs)))
  norm_num

theorem pos (i) : 0 < l.E i := Real.exp_pos _

theorem mono : Monotone l.E := fun _ _ hij =>
  Real.exp_le_exp.mpr (pow_le_pow_right₀ (one_le_two.trans l.big) hij)

theorem two_le (i) : 2 ≤ l.E i := by
  refine le_trans ?_ (l.mono (Nat.zero_le i))
  simpa [E,rung,one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)

theorem one_le (i) : 1 ≤ l.E i := one_le_two.trans (l.two_le i)

theorem sq (i) : l.E i * l.E i ≤ l.E (i+1) := by
  simp only [E, rung, ← Real.exp_add, pow_succ, Real.exp_le_exp, ← mul_two]
  exact mul_le_mul_of_nonneg_left l.big (pow_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans l.big) _)

variable {i j : ℕ} {x y : ℝ}

theorem prod : l.E i * l.E j ≤ l.E (max i j + 1) :=
  (mul_le_mul (l.mono (le_max_left i j)) (l.mono (le_max_right i j)) (l.pos j).le
    (l.pos _).le).trans (l.sq _)


theorem sum : l.E i + l.E j ≤ l.E (max i j + 1) := by
  refine (add_le_add (l.mono (le_max_left i j)) (l.mono (le_max_right i j))).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (l.two_le _) (l.pos _).le).trans (l.sq _)

structure Tiny (l : Ladder c) (i : ℕ) (x : ℝ) : Prop where
  nn : 0 ≤ x
  bound : x ≤ l.E i

structure Cost (l : Ladder c) (i : ℕ) (x : ℝ) : Prop where
  bound : x ≤ l.E i * c.goodPrec

theorem e (i) : l.Tiny i (l.E i) := ⟨(l.pos i).le, le_rfl⟩

theorem s : l.Tiny 4 c.s :=
  ⟨by positivity, ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans l.exp_s.le⟩

theorem ofSmall (hn : 0 ≤ x) (hx : x ≤ c.s) : l.Tiny 4 x := ⟨hn, hx.trans l.s.bound⟩

theorem const (x : ℝ) (hn : 0 ≤ x := by norm_num) (hx : x ≤ 1000 := by norm_num) :
    l.Tiny 4 x := l.ofSmall hn (hx.trans l.hs)

theorem eg (i) : l.Cost i (l.E i * c.goodPrec) := ⟨le_rfl⟩

theorem g : l.Cost 4 c.goodPrec := ⟨le_mul_of_one_le_left l.g_pos.le (l.one_le _)⟩

variable {l}

theorem Tiny.add (a : l.Tiny i x) (b : l.Tiny j y) : l.Tiny (max i j + 1) (x+y) :=
  ⟨add_nonneg a.nn b.nn, (add_le_add a.bound b.bound).trans l.sum⟩


theorem Tiny.mul (a : l.Tiny i x) (b : l.Tiny j y) : l.Tiny (max i j + 1) (x*y) :=
  ⟨mul_nonneg a.nn b.nn, (mul_le_mul a.bound b.bound b.nn (l.pos _).le).trans l.prod⟩

theorem Tiny.le (a : l.Tiny i x) (j) (h : i ≤ j) : x ≤ l.E j := a.bound.trans (l.mono h)

theorem Tiny.cost (a : l.Tiny i x) : l.Cost i x :=
  ⟨a.bound.trans (le_mul_of_one_le_right (l.pos _).le l.g_one)⟩

theorem Tiny.times (a : l.Tiny i x) (b : l.Cost j y) : l.Cost (max i j + 1) (x*y) := by
  refine ⟨(mul_le_mul_of_nonneg_left b.bound a.nn).trans ?_⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ l.g_pos.le
  exact (mul_le_mul_of_nonneg_right a.bound (l.pos _).le).trans l.prod

theorem Cost.add (a : l.Cost i x) (b : l.Cost j y) : l.Cost (max i j + 1) (x+y) := by
  refine ⟨(add_le_add a.bound b.bound).trans ?_⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right l.sum l.g_pos.le

theorem Cost.up (a : l.Cost i x) (j) (h : i ≤ j) : l.Cost j x :=
  ⟨a.bound.trans (mul_le_mul_of_nonneg_right (l.mono h) l.g_pos.le)⟩


theorem Cost.le (a : l.Cost i x) (j) (h : i ≤ j) : x ≤ l.E j * c.goodPrec :=
  (a.up j h).bound

theorem Cost.ceil (a : l.Cost i x) (hx : 0 ≤ x) : l.Cost (i+1) (⌈x⌉₊:ℝ) := by
  have h : l.Cost i 1 := (show l.Tiny i 1 from ⟨zero_le_one, l.one_le _⟩).cost
  exact ⟨(Nat.ceil_lt_add_one hx).le.trans ((a.add h).le _ (by omega))⟩

variable (l)

def m (_l : Ladder c) : ℕ := ⌈c.goodPrec⌉₊

def t (i : ℕ) : ℕ := ⌈l.E i * c.goodPrec⌉₊

theorem m_cost : l.Cost 5 l.m := l.g.ceil l.g_pos.le
theorem t_cost (i) : l.Cost (i+1) (l.t i) :=
  (l.eg i).ceil (mul_nonneg (l.pos i).le l.g_pos.le)
theorem le_t (i) : l.E i * c.goodPrec ≤ l.t i := Nat.le_ceil _
theorem t_pos (i) : 0 < l.t i := Nat.ceil_pos.mpr (mul_pos (l.pos _) l.g_pos)
theorem le_m : c.goodPrec ≤ l.m := Nat.le_ceil _
theorem m_ge : 2 ≤ (l.m:ℝ) := l.hg.trans l.le_m

end Ladder

/-! ### Cover -/

structure Average (d L₀ : ℕ) : Prop where
  ok (L n : ℕ) : L₀ ≤ L → L ≤ n →
    Nonempty (Fourier.Averager L (d*n/L) (Real.exp (-(n:ℝ)/2)))

namespace Ladder
variable {c : Config} (l : Ladder c)

def N := l.t 180
def len := ⌈c.goodPrec / l.E 240⌉₊


def cover (d : ℕ) : Cover where
  len := l.len
  freq := d*l.N/l.len
  prec := (l.N:ℝ)/2
  width := ⌈l.E 400⌉₊
  rank := (l.E 220)⁻¹

theorem ceil_two {x : ℝ} (h : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  rw [two_mul]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (add_le_add le_rfl h)

theorem len_le : (l.len:ℝ) ≤ l.m :=
  Nat.cast_le.mpr (Nat.ceil_mono (div_le_self l.g_pos.le (l.one_le _)))

theorem freq_le (d : ℕ) :
    ((l.cover d).freq:ℝ) ≤ d * l.E 181 * l.E 240 := by
  let f := (l.cover d).freq
  have h : (f:ℝ) * l.len ≤ d*l.N := by exact_mod_cast Nat.div_mul_le_self (d*l.N) l.len
  have g : (f:ℝ) * (c.goodPrec / l.E 240) ≤ d * (l.E 181 * c.goodPrec) :=
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg f)).trans
      (h.trans (mul_le_mul_of_nonneg_left (l.t_cost 180).bound (Nat.cast_nonneg d)))
  rw [← mul_div_assoc, div_le_iff₀ (l.pos _), ← mul_assoc,
    mul_right_comm (d * l.E 181) c.goodPrec] at g
  exact le_of_mul_le_mul_right g l.g_pos


theorem cover_valid (I : Type) [Fintype I] {d L₀ : ℕ} (ha : Average d L₀)
    (hI : l.Tiny 4 (Fintype.card I)) (hd : (d:ℝ) ≤ c.s)
    (hn : l.E 1000 ≤ c.n)
    (hL : (L₀ + 1:ℝ) * l.E 240 ≤ c.goodPrec) :
    (l.cover d).Valid I c l.m := by
  have hl : (L₀ + 1:ℝ) ≤ c.goodPrec / l.E 240 := (le_div_iff₀ (l.pos _)).mpr hL
  have w : ((l.cover d).width:ℝ) ≤ l.E 440 :=
    (ceil_two (l.one_le 400)).trans (((l.const 2).mul (l.e 400)).le _ (by decide))
  refine ⟨?_, l.len_le, Nat.ceil_pos.mpr (l.pos _), w.trans (l.four 110).le,
    Nat.cast_le.mp (w.trans ((l.mono (by decide : 440 ≤ 1000)).trans hn)), ?_, ?_, ?_⟩
  · have h₀ : L₀ ≤ l.len := Nat.cast_le.mp
      ((le_add_of_nonneg_right zero_le_one).trans (hl.trans (Nat.le_ceil _)))
    have hN : l.len ≤ l.N :=
      Nat.cast_le.mp (l.len_le.trans ((l.m_cost.le 180 (by decide)).trans (l.le_t _)))
    simpa [cover, neg_div] using ha.ok _ _ h₀ hN
  · have h := ceil_two ((le_add_of_nonneg_left (Nat.cast_nonneg L₀)).trans hl)
    apply (le_inv_mul_iff₀ (l.pos 220)).mpr
    calc
      _ ≤ l.E 220 * (4 * (2 * (c.goodPrec / l.E 240))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (l.pos _).le
      _ = l.E 220 * 8 * (c.goodPrec / l.E 240) := by ring
      _ ≤ l.E 240 * (c.goodPrec / l.E 240) :=
        mul_le_mul_of_nonneg_right (((l.e 220).mul (l.const 8)).le _ (by decide))
          (div_nonneg l.g_pos.le (l.pos _).le)
      _ ≤ _ := by rw [mul_div_cancel₀ _ (l.pos 240).ne']; exact l.le_m
  · apply (le_inv_mul_iff₀ (l.pos 220)).mpr
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (l.freq_le d) (by norm_num : (0:ℝ) ≤ 12)) (l.pos 220).le
    have t := ((l.ofSmall (Nat.cast_nonneg _) hd).mul (l.e 181)).mul (l.e 240)
    exact h.trans ((((l.e 220).mul ((l.const 12).mul t)).le 400 (by decide)).trans (Nat.le_ceil _))
  · apply (mul_inv_le_iff₀ (l.pos 220)).mpr
    rw [Config.rankRatio, Real.exp_neg, ← l.four, le_inv_mul_iff₀ (l.pos _)]
    exact ((l.e 200).mul hI).le _ (by decide)

end Ladder


/-! ### Budget allocation -/

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {c : Config} {K : IntermediateField ℚ ℂ} (A : AffRep I B) (L : LogData K I)

namespace Ladder

variable (l : Ladder c)

/-- Common inputs to certify the two models (original, split). -/
structure Inputs [NeZero c.n] (l : Ladder c) (C : Cover) : Prop where
  valid : c.Valid B
  hI : l.Tiny 4 (Fintype.card I)
  cover : C.Valid I c l.m
  prec : l.E 160 * c.goodPrec ≤ C.prec
  hn : log c.n ≤ exp c.s
  hk : log c.k ≤ exp c.s
  dim : log (Fintype.card (Pos I c.n l.m × Joint B c)) ≤ l.m
  eval (i : I) : (flow A c i).evalCost ≤ exp l.m

theorem cover_prec (d : ℕ) : l.E 160 * c.goodPrec ≤ (l.cover d).prec := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_comm _ 2]
  exact (((l.const 2).times (l.eg 160)).le 180 (by decide)).trans (l.le_t 180)

def H (i : ℕ) := l.E (i+24) * c.goodPrec

def model (l : Ladder c) (d i : ℕ) : Model A L c l.m := ⟨l.t i, d, l.H i⟩

def b (i : ℕ) := 99 * l.E 16 * l.t i

theorem b_cost {i : ℕ} (h : 32 ≤ i) : l.Cost (i+3) (l.b i) :=
  (((l.const 99).mul (l.e 16)).times (l.t_cost i)).up _ (by omega)


theorem step_cost {i : ℕ} (h : 32 ≤ i) : l.Cost (i+25) (c.stepPrec (l.H i)) := by
  rw [Config.stepPrec, ← l.four]
  exact ((l.e 40).times (l.eg (i+24))).up _ (by omega)

theorem step_le :
    c.stepPrec (l.H 32) + 1 + l.t 32 ≤ l.t 80 :=
  let h := ((l.step_cost (le_refl 32)).add (l.const 1).cost).add (l.t_cost 32)
  (h.le 80 (by decide)).trans (l.le_t _)

omit [DecidableEq I] in
theorem loss {i : ℕ} {x : ℝ} (hx : l.Cost i x) (hi : 5 ≤ i) (hI : l.Tiny 4 (Fintype.card I)) :
    l.Cost (i+3) (Thread.loss I x l.m) :=
  (hI.times ((hx.add l.m_cost).add (l.const 2).cost)).up _ (by omega)

variable {A L l} [NeZero c.n] {C : Cover}

omit [DecidableEq B] [NeZero c.n] in
theorem k_pos (v : c.Valid B) : 0 < c.k :=
  Nat.cast_pos.mp ((Real.exp_pos _).trans_le v.k_ge)

theorem Inputs.log_joint_le (e : l.Inputs A C) :
    log (Fintype.card (Joint B c)) ≤ l.E 16 := by
  have hB := l.ofSmall (Nat.cast_nonneg _) (Nat.cast_le.mpr e.valid.b_le)
  have a := ((l.const 200).mul hB).add (l.const 1)
  refine (log_joint B c (k_pos e.valid)).trans ?_
  have hk := e.hk.trans l.exp_s.le
  refine (mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_self (by positivity)) hk)
    (by positivity)).trans ?_
  exact (((l.const 3).mul hB).mul (a.add (l.e 4))).le _ (by decide)


theorem Inputs.certify (e : l.Inputs A C) (hf : Fixed A L c.s)
    {d : ℕ} (hd : Den L d) (hs : (d:ℝ) ≤ c.s) (i : ℕ) (hi : 32 ≤ i) (hi' : i ≤ 80) :
    (l.model A L d i).Criteria C (l.b i) := by
  let M := l.model A L d i
  have mid := ((l.b_cost hi).add ((l.const 3).times (l.t_cost i))).add
    (((l.const 17).add l.s).times l.m_cost)
  have slot : l.Cost (i+12) (M.slotCost (l.b i)) :=
    (l.s.cost.add (mid.add l.m_cost)).up _ (by omega)
  have peel : l.Cost (i+12) (M.peelCost (l.b i)) :=
    ((l.s.times l.m_cost).add mid).up _ (by omega)
  have charge := l.loss slot (by omega) e.hI
  refine ⟨l.m_ge, l.t_pos _, l.g_pos.le, hf, hd, e.cover, e.dim, e.eval, ?_, ?_,
    charge.le (i+24) (by omega), ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (l.pos _).le) (Nat.cast_nonneg _)

  · rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr (M.factor_pos hd.pos))]
    have ht := (l.m_cost.le i (by omega)).trans (l.le_t i)
    have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.pos
    exact log_scale (NeZero.pos c.n) hd.pos (l.one_le 16) (Nat.cast_le.mp ht) (l.t_pos i)
      ((e.hn.trans l.exp_s.le).trans (l.mono (by decide)))
      ((Real.log_le_self hd0.le).trans (hs.trans (l.s.le _ (by decide)))) e.log_joint_le
  · have u := (((l.const 9).mul l.s).times l.m_cost).add ((l.const 13).times l.m_cost)
    have v := l.loss ((l.s.mul (l.const 2)).cost.add l.m_cost) (by decide) e.hI
    have g := ((l.s.cost.add u).add l.m_cost).add (l.g.add v)
    exact (g.le i (by omega)).trans (l.le_t i)
  · have u := ((l.s.add (l.s.mul (l.const 2))).cost.add peel).add l.m_cost
    exact ((u.add ((l.step_cost hi).add charge)).le 160 (by omega)).trans e.prec
  · exact l.g.le (i+24) (by omega)
  · rw [← l.four]
    exact (l.eg (i+24)).le 160 (by omega)


end Ladder

/-! ### Early and late choices -/

structure Early (A : AffRep I B) (L : LogData K I) (s d : ℕ) : Prop where
  fixed : Fixed A L s
  den : Den L d
  small : (d:ℝ) ≤ s

omit [DecidableEq I] in
theorem eventually_early :
    ∀ᶠ s : ℕ in atTop, ∃ d, Early A L s d := by
  obtain ⟨d,hd⟩ := exists_den L
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_fixed A L),
    eventually_ge_atTop d] with s hf hs
  exact ⟨d, hf, hd, Nat.cast_le.mpr hs⟩

/-- Majorant for position × payload dimension. -/
def sizeConst (I B : Type) [Fintype I] [Fintype B] [DecidableEq B] (c : Config) : ℝ :=
  ((c.n:ℝ) * (2 * (c.k:ℝ)^1000))^(Fintype.card I) * Fintype.card (Joint B c)

structure Late (A : AffRep I B) (c : Config) : Prop where
  size : sizeConst I B c * c.ℓ ^ Fintype.card I ≤ exp c.ℓ
  eval (i : I) : (flow A c i).evalCost ≤ exp c.ℓ

open Topology


theorem eventually_poly (a : ℝ) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, a * x ^ n ≤ exp x := by
  have h : Tendsto (fun x : ℝ => a * (x ^ n * exp (-x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul a
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with x hx
  change a * (x ^ n * exp (-x)) ≤ 1 at hx
  rwa [← mul_assoc, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at hx

theorem eventually_late (s k n : ℕ) :
    ∀ᶠ ℓ : ℝ in atTop, Late A {s, k, n, ℓ} := by
  let c : Config := {s, k, n, ℓ := 0}
  have h : ∀ᶠ ℓ : ℝ in atTop, ∀ i, (flow A c i).evalCost ≤ exp ℓ :=
    eventually_all.mpr fun _ => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h, eventually_poly (sizeConst I B c) (Fintype.card I)] with ℓ he hs
  refine ⟨hs, ?_⟩
  intro i
  exact (evalCost_change A (c := c) i ℓ).le.trans (he i)

variable {A L}


theorem Late.size_le [NeZero c.n] (e : Late A c) (l : Ladder c) :
    (Fintype.card (Pos I c.n l.m × Joint B c):ℝ) ≤ exp c.ℓ := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  push_cast
  have hm : (l.m:ℝ) ≤ 2 * c.goodPrec := Ladder.ceil_two l.g_one
  calc
    _ ≤ ((c.n:ℝ) * (2 * c.goodPrec))^Fintype.card I * Fintype.card (Joint B c) := by gcongr
    _ = sizeConst I B c * c.ℓ ^ Fintype.card I := by
      rw [Config.goodPrec, sizeConst, ← mul_assoc 2, ← mul_assoc (c.n:ℝ), mul_pow _ c.ℓ,
        mul_right_comm]
    _ ≤ _ := e.size

theorem Late.position [NeZero c.n] (e : Late A c) (l : Ladder c) :
    (Fintype.card (Pos I c.n l.m):ℝ) ≤ exp c.ℓ := by
  refine le_trans ?_ (e.size_le l)
  rw [Fintype.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Fintype.card_pos)

theorem Late.dim [NeZero c.n] (e : Late A c) (l : Ladder c) (hm : c.ℓ ≤ l.m) :
    log (Fintype.card (Pos I c.n l.m × Joint B c)) ≤ l.m := by
  have : NeZero l.m := ⟨(Nat.ceil_pos.mpr l.g_pos).ne'⟩
  exact le_trans ((Real.log_le_iff_le_exp (by positivity)).mpr (e.size_le l)) hm


theorem build (v : c.Valid B) (hn : log c.n ≤ exp c.s) (hk : log c.k ≤ exp c.s)
    {d L₀ d₁ d₂ : ℕ} (ha : Average d L₀)
    (e₁ : Early A L c.s d₁) (e₂ : Early A (LogData.zero K I) c.s d₂)
    (hs : 1000 ≤ c.s) (hi : Fintype.card I ≤ c.s) (hd : d ≤ c.s)
    (late : Late A c) (hl : 2 ≤ c.ℓ)
    (hl' : (L₀ + 1:ℝ) * rung c.s 240 ≤ c.ℓ) :
    HasWorlds A L c := by
  have hl0 : 0 ≤ c.ℓ := (by norm_num : (0:ℝ) ≤ 2).trans hl
  have hg : c.ℓ ≤ c.goodPrec :=
    le_mul_of_one_le_left hl0 (one_le_pow₀ (by exact_mod_cast Ladder.k_pos v))
  let l : Ladder c := ⟨by exact_mod_cast hs, hl.trans hg⟩
  have hn' : l.E 1000 ≤ c.n := (l.four 250).le.trans v.n_ge
  have : NeZero c.n := ⟨(Nat.cast_pos.mp ((l.pos _).trans_le hn')).ne'⟩
  have hI := l.ofSmall (Nat.cast_nonneg _) (Nat.cast_le.mpr hi)
  have hm : c.ℓ ≤ l.m := hg.trans l.le_m
  have inp : l.Inputs A (l.cover d) :=
    ⟨v, hI, l.cover_valid I ha hI (Nat.cast_le.mpr hd) hn' (hl'.trans hg), l.cover_prec _,
      hn, hk, late.dim l hm, fun i => (late.eval i).trans (Real.exp_le_exp.mpr hm)⟩

  have src := inp.certify e₁.fixed e₁.den e₁.small 32 le_rfl (by decide)
  have tgt := inp.certify e₂.fixed e₂.den e₂.small 80 (by decide) le_rfl
  exact src.worlds tgt (late.position l) hl0 l.step_le

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Filter

public theorem Spec.assemblyStep : Spec := by
  intro K I B _ _ _ A L
  classical
  obtain ⟨d,L₀,ha⟩ := Fourier.averaging
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_early A L, eventually_early A (LogData.zero K I),
    eventually_ge_atTop 1000, eventually_ge_atTop (Fintype.card I), eventually_ge_atTop d]
    with s e e' hs hi hd k n hn hk
  obtain ⟨_,e⟩ := e
  obtain ⟨_,e'⟩ := e'
  filter_upwards [eventually_late A s k n, eventually_ge_atTop 2,
    eventually_ge_atTop ((L₀ + 1:ℝ) * rung s 240)] with ℓ late hl hl' c v
  exact build v hn hk ⟨ha⟩ e e' hs hi hd late hl hl'

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
