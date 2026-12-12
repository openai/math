module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTorsion
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic
public import OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan

/-!
# Joint order and integrality estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Multiplier

open Nat (Primes)
open UpperHalfPlane
open scoped MatrixGroups
open MixedTate.Elliptic MixedTate.Elliptic.MCurve
open Filter Topology
open LaurentSeries

variable {p : Primes}

def O (p : Primes) : Subring ℂ where
  carrier := {z | Integral p z}
  add_mem' := Integral.add
  mul_mem' := Integral.mul
  neg_mem' := Integral.neg
  zero_mem' := .zero _
  one_mem' := .one _

def ExpInt (p : Primes) (f : ℍ → ℂ) : Prop :=
  ∃ (n : ℕ+) (s : ℂ⸨X⸩), HasExpansion n f s ∧ Over (O p) s

namespace ExpInt

variable {f g : ℍ → ℂ}

theorem of_exp {n : ℕ} [NeZero n] {s : ℂ⸨X⸩}
    (hf : HasExpansion n f s) (hs : Over (O p) s) : ExpInt p f :=
  ⟨⟨n, NeZero.pos n⟩, s, hf, hs⟩

theorem const {a : ℂ} (ha : Integral p a) : ExpInt p (fun _ => a) := by
  apply of_exp (HasExpansion.C (N:=1) _)
  intro i
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split
  exacts [ha, (O p).zero_mem]

theorem add (hf : ExpInt p f) (hg : ExpInt p g) : ExpInt p (f + g) := by
  obtain ⟨m,s,hf,hs⟩ := hf
  obtain ⟨n,t,hg,ht⟩ := hg
  have eg := hg.expand m
  rw [mul_comm] at eg
  exact of_exp ((hf.expand n).add eg) ((hs.expand n).add (ht.expand m))

theorem neg (hf : ExpInt p f) : ExpInt p (-f) := by
  obtain ⟨m,s,hf,hs⟩ := hf
  exact of_exp hf.neg fun i => by rw [HahnSeries.coeff_neg]; exact (O p).neg_mem (hs _)

theorem mul (hf : ExpInt p f) (hg : ExpInt p g) : ExpInt p (f * g) := by
  obtain ⟨m,s,hf,hs⟩ := hf
  obtain ⟨n,t,hg,ht⟩ := hg
  have eg := hg.expand m
  rw [mul_comm] at eg
  exact of_exp ((hf.expand n).mul eg) ((hs.expand n).mul (ht.expand m))

theorem inv_one (hf : ExpInt p f) (lim : Tendsto f atImInfty (𝓝 1)) : ExpInt p f⁻¹ := by
  obtain ⟨m,s,hf,hs⟩ := hf
  refine of_exp hf.inv (hs.inv_monic (n:=0)
    (hf.bounded_iff.mp (lim.isBigO_one ℝ)) ?_)
  have e := (hf.sub HasExpansion.one).zero_iff.mp (show Tendsto _ _ (𝓝 0) from
    (sub_self (1:ℂ)) ▸ lim.sub_const (1:ℂ))
  simpa [sub_eq_zero] using HahnSeries.coeff_eq_zero_of_lt_orderTop (i:=(0:ℤ)) e

theorem inv (hf : ExpInt p f) {u : ℂ} (lim : Tendsto f atImInfty (𝓝 u))
    (hu : pnorm p u = 1) : ExpInt p f⁻¹ := by
  have hi : Integral p u⁻¹ := by simp [Integral, hu]
  have hne : u ≠ 0 := by rintro rfl; simp at hu
  have H := (const hi).mul (((const hi).mul hf).inv_one
    ((inv_mul_cancel₀ hne) ▸ lim.const_mul u⁻¹))
  convert H using 1
  ext z
  rw [Pi.inv_apply, Pi.mul_apply, Pi.inv_apply, Pi.mul_apply, mul_inv, inv_inv,
    ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
end ExpInt

def qpow (r : ℚ) (z : ℍ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z * r)

theorem qpow_ne (r : ℚ) (z : ℍ) : qpow r z ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem qpow_zero : qpow 0 = 1 := by ext; simp [qpow]
theorem qpow_add (r s : ℚ) : qpow (r+s) = qpow r * qpow s := by
  ext; simp [qpow, mul_add, Complex.exp_add]
theorem qpow_neg (r : ℚ) : qpow (-r) = (qpow r)⁻¹ := by ext; simp [qpow,Complex.exp_neg]

theorem qpow_div (i : ℤ) (n : ℕ) : qpow (i / (n:ℚ)) = MCurve.q n ^ i := by
  ext z
  simp only [qpow, Pi.pow_apply, MCurve.q, Function.Periodic.qParam]
  rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

theorem qpow_nat (i n : ℕ) : qpow (i / (n:ℚ)) = MCurve.q n ^ i := by
  simpa using qpow_div i n

theorem qpow_zero_at {r} (hr : 0 < r) : Tendsto (qpow r) atImInfty (𝓝 0) := by
  have : 0 < r.num := Rat.num_pos.mpr hr
  lift r.num to ℕ using this.le with m hm
  have : 0 < m := by omega
  rw [← Rat.num_div_den r, ← hm, Int.cast_natCast, qpow_nat]
  have hd : NeZero r.den := ⟨r.den_ne_zero⟩
  simpa [zero_pow this.ne'] using! (tendsto_q_zero r.den).pow m

theorem ExpInt.qpow (r : ℚ) : ExpInt p (qpow r) := by
  rw [← Rat.num_div_den r, qpow_div]
  have : NeZero r.den := ⟨r.den_ne_zero⟩
  exact of_exp (HasExpansion.single _) (fun i => by
    rw [HahnSeries.coeff_single]
    split
    exacts [(O p).one_mem, (O p).zero_mem])

/-- Integral Laurent coefficients and order at least r (relative to full-width q). -/
structure Clean (p : Primes) (r : ℚ) (f : ℍ → ℂ) : Prop where
  integral : ExpInt p f
  growth : IsBoundedAtImInfty (qpow (-r) * f)

def Lead (r : ℚ) (f : ℍ → ℂ) (u : ℂ) : Prop :=
  Tendsto (qpow (-r) * f) atImInfty (𝓝 u)

variable {r s : ℚ} {f g : ℍ → ℂ} {u v : ℂ}

theorem Lead.sub (hf : Lead r f u) (hg : Lead r g v) : Lead r (f-g) (u-v) := by
  rw [Lead,mul_sub]; exact Tendsto.sub hf hg

theorem Lead.lower (hf : Lead r f u) (h : s < r) : Lead s f 0 := by
  rw [Lead, show -s = r-s + -r by ring, qpow_add, mul_assoc]
  exact (zero_mul u) ▸ (qpow_zero_at (sub_pos.mpr h)).mul hf

namespace Clean

theorem of_lead (hf : ExpInt p f) (lim : Lead r f u) : Clean p r f :=
  ⟨hf,Tendsto.isBigO_one ℝ lim⟩

theorem zero_order (hf : ExpInt p f) (hb : IsBoundedAtImInfty f) : Clean p 0 f :=
  ⟨hf, by simpa⟩

theorem bounded (hf : Clean p 0 f) : IsBoundedAtImInfty f := by simpa using hf.growth

theorem const {a : ℂ} (ha : Integral p a) : Clean p 0 (fun _ => a) :=
  zero_order (ExpInt.const ha) (tendsto_const_nhds.isBigO_one ℝ)

theorem one : Clean p 0 1 := const (.one _)

theorem mono (hf : Clean p r f) (h : s ≤ r) : Clean p s f := by
  rcases h.eq_or_lt with rfl|h
  · exact hf
  refine ⟨hf.integral, ?_⟩
  rw [show -s = r-s + -r by ring, qpow_add, mul_assoc]
  exact BoundedAtFilter.mul ((qpow_zero_at (sub_pos.mpr h)).isBigO_one ℝ) hf.growth

theorem add (hf : Clean p r f) (hg : Clean p r g) : Clean p r (f+g) :=
  ⟨hf.integral.add hg.integral, by rw [mul_add]; exact hf.growth.add hg.growth⟩

theorem neg (hf : Clean p r f) : Clean p r (-f) :=
  ⟨hf.integral.neg, by rw [mul_neg]; exact hf.growth.neg⟩

theorem sub (hf : Clean p r f) (hg : Clean p r g) : Clean p r (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem mul (hf : Clean p r f) (hg : Clean p s g) : Clean p (r+s) (f*g) := by
  refine ⟨hf.integral.mul hg.integral, ?_⟩
  rw [neg_add, qpow_add, mul_mul_mul_comm]
  exact hf.growth.mul hg.growth

theorem pow (hf : Clean p r f) (n : ℕ) : Clean p (n*r) (f^n) := by
  induction n with
  | zero => simpa using (one (p:=p))
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul hf

theorem prod {ι : Type*} {r : ι → ℚ} {f : ι → ℍ → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Clean p (r i) (f i)) : Clean p (∑ i ∈ s, r i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (p:=p))
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

theorem inv (hf : Clean p r f) (lim : Lead r f u) (hu : pnorm p u = 1) :
    Clean p (-r) f⁻¹ := by
  have hne : u ≠ 0 := by rintro rfl; simp at hu
  refine of_lead ?_ (u:=u⁻¹) ?_
  · have H := ((ExpInt.qpow (-r)).mul hf.integral).inv lim hu
    convert (ExpInt.qpow (-r)).mul H using 1
    ext z; rw [Pi.mul_apply, Pi.inv_apply, Pi.inv_apply, Pi.mul_apply, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (qpow_ne _ z), one_mul]
  · rw [Lead, qpow_neg (-r)]
    convert Tendsto.inv₀ lim hne using 1
    ext z; rw [Pi.mul_apply, Pi.inv_apply, Pi.inv_apply, Pi.mul_apply, mul_inv]

end Clean

/-! ## Level one examples -/

open ModularForm

theorem clean_one {f : ℍ → ℂ} {s : ℂ⸨X⸩} (e : HasExpansion 1 f s)
    (hs : Over (O p) s) (hs' : ∀ i : ℤ, i ≤ 0 → s.coeff i = 0) :
    Clean p 1 f := by
  refine ⟨.of_exp e hs, ?_⟩
  have q := qpow_div (-1) 1
  norm_num only [Int.cast_neg, Int.cast_one, Nat.cast_one, div_one] at q
  rw [q]
  refine ((HasExpansion.single (-1)).mul e).bounded_iff.mpr ?_
  rw [← WithTop.coe_zero, HahnSeries.le_orderTop_iff_forall]
  intro i hi
  rw [HahnSeries.coeff_single_mul, hs', mul_zero]
  rw [WithTop.coe_lt_coe] at hi
  omega

theorem Clean.discr (p : Primes) : Clean p 1 discriminant := by
  refine clean_one weakD.has (overD _) fun i hi =>
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hi) (weakD.has.zero_iff.mp zeroD))
open Exponential.ME

theorem clean_eis {k : ℤ} (f : ModularForm 𝒮ℒ k) {m : ℕ} {c : ℤ} (hc : (c:ℂ) ≠ 0)
    (h : ∀ n, (qExpansion 1 f).coeff n = (eisCoeff m c n : ℂ)) :
    Clean p 1 ((c:ℂ)⁻¹ • (⇑f - 1)) := by
  have neg (i : ℤ) (hi : i ≤ 0) :
      ((c:ℂ)⁻¹ • ((qExpansion 1 f : ℂ⸨X⸩) - 1)).coeff i = 0 := by
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_sub, HahnSeries.coeff_one]
    rcases hi.eq_or_lt with rfl|hi
    · rw [show (0:ℤ) = ↑(0:ℕ) by rfl, coeff_coe_powerSeries, h]
      simp [eisCoeff]
    · rw [(hasOrder_coe _).coeff_eq_zero hi]
      simp [hi.ne]
  refine clean_one (((has_level_one f).sub HasExpansion.one).smul _) ?_ neg
  intro i
  rcases le_or_gt i 0 with hi|hi
  · rw [neg i hi]
    exact (O p).zero_mem
  lift i to ℕ using hi.le
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_sub, HahnSeries.coeff_one,
    coeff_coe_powerSeries, h, ite_eq_right hi.ne', sub_zero, eisCoeff,
    ite_eq_right (by omega), Int.cast_mul, smul_eq_mul, inv_mul_cancel_left₀ hc]
  exact intCast_mem _ _
namespace Clean

theorem smul (hf : Clean p r f) {a : ℂ} (ha : Integral p a) : Clean p r (a • f) :=
  (zero_add r) ▸ (const ha).mul hf

theorem e4' (p : Primes) : Clean p 1 ((240:ℂ)⁻¹ • (⇑E₄ - 1)) := by
  simpa using clean_eis (p:=p) _ (by norm_num) Modular.qexp_E4

theorem e6' (p : Primes) : Clean p 1 ((-504:ℂ)⁻¹ • (⇑E₆ - 1)) := by
  simpa using clean_eis (p:=p) _ (by norm_num) Modular.qexp_E6

theorem e4 (p : Primes) : Clean p 0 E₄ :=
  zero_order (.of_exp weakE4.has (overE4 _)) (ModularFormClass.bdd_at_infty _)

theorem e46 (p : Primes) : Clean p 1 ((12:ℂ)⁻¹ • (⇑E₄ - ⇑E₆)) := by
  convert ((e4' p).smul (.natCast _ 20)).add ((e6' p).smul (.natCast _ 42)) using 1
  ext; simp; ring

end Clean

/-! ## Lambert terms -/

section Lambert

variable (L : LambertData) (N : ℕ) [NeZero N]

def lam (a : ℂ) (m : ℕ) (z : ℍ) : ℂ :=
  a * q N z ^ m * L.R (q N z ^ N) (a * q N z ^ m)

def lamLC (a : ℂ) (m : ℕ) : ℂ := if m = 0 then a / (1-a)^2 else a

theorem lead_lam {a : ℂ} {m : ℕ} (ha : m = 0 → a ≠ 1) :
    Lead (m / (N:ℚ)) (lam L N a m) (lamLC a m) := by
  have q0 := tendsto_q_zero N
  have q1 : Tendsto (fun z => q N z ^ N) atImInfty (𝓝 0) := by
    simpa [zero_pow (NeZero.ne N)] using q0.pow N
  have au := (q0.pow m).const_mul a
  have h : a * 0^m ≠ 1 := by by_cases hm : m = 0 <;> simp [hm, ha]
  have dom := lambertDomain_zero h
  have e : a * L.R 0 (a * 0^m) = lamLC a m := by
    rw [L.recur_R dom]
    by_cases hm : m = 0 <;> simp [lamLC, hm, div_eq_mul_inv]
  rw [Lead, qpow_neg, qpow_nat, ← e]
  apply Tendsto.congr' _ (((L.analytic_R dom).continuousAt.tendsto.comp (q1.prodMk_nhds au)).const_mul a)
  filter_upwards with z
  simp [lam, Function.uncurry]; field_simp [q_ne]

theorem int_lam_pos {a : ℂ} {m : ℕ} (ha : Integral p a) (hm : m ≠ 0) :
    ExpInt p (lam L N a m) := by
  let T := (O p).comap (Pi.evalRingHom (fun _ : Unit => ℂ) ())
  have c : TaylorOver T (fun _ _ => a) := TaylorOver.C ha
  have v := c.mul (TaylorOver.X.pow m)
  have t := v.mul (TaylorOver.R L (TaylorOver.X.pow N) v
    (fun _ => zero_pow (NeZero.ne N)) (by simp [hm]))
  exact ExpInt.of_exp (n:=N) (HasExpansion.ofDisk_taylor (t.analytic ()))
    (over_coe.mpr (fun n => t.mem n))

theorem int_lam {a : ℂ} {m : ℕ} (ha : Integral p a)
    (h : m = 0 → pnorm p (1-a) = 1 ∧ ∀ z, LambertDomain (q N z ^ N) a) :
    ExpInt p (lam L N a m) := by
  by_cases hm : m = 0
  · obtain ⟨hn,dom⟩ := h hm
    have hu : Integral p (a / (1-a)^2) := by
      rw [Integral, map_div₀, map_pow, hn, one_pow, div_one]
      exact ha
    convert (ExpInt.const hu).add (int_lam_pos L N ha (NeZero.ne N)) using 1
    ext z
    simp only [lam, hm, pow_zero, mul_one, Pi.add_apply]
    rw [L.recur_R (dom z)]; ring
  exact int_lam_pos L N ha hm

end Lambert

/-! ## Torsion coordinates -/

open ZMod (stdAddChar)

theorem pnorm_nat {N : ℕ} (hN : p.val.Coprime N) : pnorm p (N:ℂ) = 1 := by
  rw [pnorm_def, map_natCast]
  simpa using (PadicAlgCl.norm_extends p N).trans (Padic.norm_natCast_eq_one_iff.mpr hN)

theorem pnorm_root (p : Primes) {N : ℕ} (hN : N ≠ 0) {a : ℂ} (ha : a^N = 1) :
    pnorm p a = 1 := by
  rw [← pow_left_inj₀ ((pnorm p).nonneg _) zero_le_one hN, ← map_pow, ha, map_one, one_pow]

variable {N : ℕ} [NeZero N]

theorem pnorm_diff_one (hN : p.val.Coprime N) {a : ℂ} (ha : a^N = 1) (hne : a ≠ 1) :
    pnorm p (1-a) = 1 := by
  apply le_antisymm ((Integral.one _).sub (pnorm_root p (NeZero.ne _) ha).le)
  by_contra! hc
  have h := Close.sum (fun i (_ : i ∈ Finset.range N) => Close.pow hc i (.one p))
  rw [Close, geom_sum_eq hne, ha] at h
  simp [pnorm_nat hN] at h

theorem pnorm_diff (hN : p.val.Coprime N) {a b : ℂ} (ha : a^N = 1) (hb : b^N = 1)
    (hne : a ≠ b) : pnorm p (a-b) = 1 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp [NeZero.ne N] at ha
  rw [show a-b = a*(1-b/a) by field_simp, map_mul, pnorm_root p (NeZero.ne _) ha, one_mul]
  exact pnorm_diff_one hN (by rw [div_pow, ha, hb, div_one]) ((div_eq_one_iff_eq ha0).not.mpr hne.symm)

def angle (a : ZMod N) : ℚ := min (a.val / (N:ℚ)) (1 - a.val / (N:ℚ))

theorem angle_nonneg (a : ZMod N) : 0 ≤ angle a := by
  have hlt : (a.val : ℚ) < N := by exact_mod_cast ZMod.val_lt a
  have := NeZero.pos N
  exact le_min (by positivity) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hlt.le))

omit [NeZero N] in
theorem angle_le_half (a : ZMod N) : angle a ≤ 1 / 2 := by unfold angle; grind

omit [NeZero N] in
@[simp] theorem angle_zero : angle (0 : ZMod N) = 0 := by simp [angle]

@[simp] theorem angle_neg (a : ZMod N) : angle (-a) = angle a := by
  by_cases ha : a = 0
  · simp [ha]
  have : NeZero a := ⟨ha⟩
  have := NeZero.pos N
  rw [angle, angle, ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt _).le, sub_div,
    div_self (by positivity), sub_sub_cancel, min_comm]

def t (v : Row N) : ℚ := angle (v 0)
@[simp] theorem t_neg (v : Row N) : t (-v) = t v := angle_neg _
theorem t_nonneg (v : Row N) : 0 ≤ t v := angle_nonneg _
omit [NeZero N] in
theorem t_le_half (v : Row N) : t v ≤ 1/2 := angle_le_half _

abbrev X (v : Row N) := torsion 2 v

theorem X_neg {v : Row N} (hv : v ≠ 0) : X (-v) = X v :=
  funext fun z => (torsionX_eq (neg_ne_zero.mpr hv) hv z).mpr (Or.inr (neg_add_cancel v))
def shift (v : Row N) := X v - (fun _ => 1 / 12)

def lc (v : Row N) : ℂ := lamLC (stdAddChar (v 1)) (v 0).val

omit [NeZero N] in
theorem Lead.add (hf : Lead r f u) (hg : Lead r g v) : Lead r (f+g) (u+v) := by
  rw [Lead,mul_add]; exact Tendsto.add hf hg

theorem series [Weighted] (hN : p.val.Coprime N) {v : Row N} (hv : v ≠ 0) :
    Clean p (t v) (shift v) ∧
    (2 * (v 0).val < N → Lead (t v) (shift v) (lc v)) := by
  obtain ⟨L,h⟩ := lambert_formula N
  let A := stdAddChar (v 1)
  let B := A ^ (N-1)
  let m := (v 0).val
  have hm : m < N := ZMod.val_lt _
  have np := NeZero.pos N
  have hp := char_pow (v 1)
  have ha := char_ne_one hv
  have hz : (N-m) ≠ 0 := by omega
  have hi : Integral p A := (pnorm_root p np.ne' hp).le
  have eq : shift v = lam L N A m + lam L N B (N-m) -
      (lam L N 1 N + lam L N 1 N) := by
    ext z
    simp [shift, X, (h v hv z).2, coord, LambertData.X, lam, A, m, B]
    ring
  rw [eq]
  have L1 := lead_lam L N ha
  have L2 := lead_lam L N (a:=B) (fun e => (hz e).elim)
  have L3 := lead_lam L N (a:=1) (fun e => (np.ne' e).elim)
  rw [Nat.cast_sub hm.le, sub_div, div_self (by positivity)] at L2
  rw [div_self (by positivity)] at L3
  have t1 : t v < 1 := (t_le_half v).trans_lt (by norm_num)
  constructor
  · have c1 := Clean.of_lead (int_lam L N hi (fun e =>
      ⟨pnorm_diff_one hN hp (ha e), fun z => by
        simpa [A, show (v 0).val = 0 from e] using (h v hv z).1⟩)) L1
    have c2 := Clean.of_lead (int_lam_pos L N (hi.pow _) hz) L2
    have c3 := (Clean.of_lead (int_lam_pos L N (.one p) np.ne') L3).mono t1.le
    exact ((c1.mono (min_le_left ..)).add (c2.mono (min_le_right ..))).sub (c3.add c3)
  · intro small
    have h : (m:ℚ) / N < 1/2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
      exact_mod_cast small
    have tv : t v = (m:ℚ) / N := min_eq_left (by linarith)
    rw [← tv] at L1
    have l3 := L3.lower t1
    simpa using! (L1.add (L2.lower (by linarith))).sub (l3.add l3)

variable {v w : Row N}

theorem lc_val (hN : p.val.Coprime N) (hv : v ≠ 0) : pnorm p (lc v) = 1 := by
  have h := char_pow (v 1)
  have e := pnorm_root p (NeZero.ne N) h
  rw [lc, lamLC]
  split
  next ha =>
    rw [map_div₀, map_pow, pnorm_diff_one hN h (char_ne_one hv ha), e, one_pow, div_one]
  exact e

theorem lc_sub (hN : p.val.Coprime N) (hv : v ≠ 0) (hw : w ≠ 0) (hne : v ≠ w)
    (hneg : v + w ≠ 0) (eq : v 0 = w 0) :
    pnorm p (lc v - lc w) = 1 := by
  have h := char_pow (v 1)
  have i := char_pow (w 1)
  have e := pnorm_diff hN h i
    (fun he => hne (row_ext eq (ZMod.injective_stdAddChar he)))
  rw [lc,lc,lamLC,lamLC,eq]
  split
  · rename_i ha
    have hv' := char_ne_one hv (eq ▸ ha)
    have hw' := char_ne_one hw ha
    let a := stdAddChar (v 1)
    let b := stdAddChar (w 1)
    have ea : 1 - a ≠ 0 := sub_ne_zero.mpr hv'.symm
    have eb : 1 - b ≠ 0 := sub_ne_zero.mpr hw'.symm
    have em : a*b ≠ 1 := by
      intro hm
      apply hneg
      refine row_ext (by simp [eq, (ZMod.val_eq_zero _).mp ha])
        (ZMod.injective_stdAddChar ?_)
      simpa [AddChar.map_add_eq_mul] using! hm
    rw [show a/(1-a)^2 - b/(1-b)^2 = (a-b)*(1-a*b)/((1-a)^2*(1-b)^2) by
          field_simp; ring,
      map_div₀, map_mul, map_mul, map_pow, map_pow, e,
      pnorm_diff_one hN (by rw [mul_pow,h,i,one_mul]) em,
      pnorm_diff_one hN h hv', pnorm_diff_one hN i hw']
    norm_num
  · exact e

def Short (v : Row N) : Prop := 2 * (v 0).val < N

theorem short (hv : Short v) : t v = (v 0).val / (N:ℚ) := by
  have h : (v 0).val / (N:ℚ) < 1/2 := by
    have := NeZero.pos N
    rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast (show 2 * _ < N from hv)
  exact min_eq_left (by linarith)

theorem short_inj (hv : Short v) (hw : Short w) (eq : t v = t w) : v 0 = w 0 := by
  have := NeZero.pos N
  rw [short hv, short hw, div_left_inj' (by positivity)] at eq
  exact ZMod.val_injective _ (by exact_mod_cast eq)

theorem exists_short (hn : Odd N) (hv : v ≠ 0) :
    ∃ w : Row N, Short w ∧ w ≠ 0 ∧ t w = t v ∧ X w = X v := by
  by_cases h : Short v
  · exact ⟨v,h,hv,rfl,rfl⟩
  refine ⟨-v, ?_, neg_ne_zero.mpr hv,t_neg _, X_neg hv⟩
  unfold Short at *
  have : NeZero (v 0) := ⟨fun e => h (by rw [e, ZMod.val_zero, mul_zero]; exact NeZero.pos _)⟩
  rw [Pi.neg_apply,ZMod.val_neg_of_ne_zero]
  obtain ⟨_,_⟩ := hn; omega

namespace Clean

variable [Weighted]

theorem invDiff (hN : p.val.Coprime N) (hn : Odd N)
    (hv : v ≠ 0) (hw : w ≠ 0) (hne : X v ≠ X w) :
    Clean p (-min (t v) (t w)) (X v - X w)⁻¹ := by
  obtain ⟨a,sa,ha,ta,ea⟩ := exists_short hn hv
  obtain ⟨b,sb,hb,tb,eb⟩ := exists_short hn hw
  rw [← ta, ← tb, ← ea, ← eb, show X a-X b = shift a-shift b from
    (sub_sub_sub_cancel_right ..).symm]
  obtain ⟨ca,la⟩ := series hN ha
  obtain ⟨cb,lb⟩ := series hN hb
  specialize la sa; specialize lb sb
  rcases lt_trichotomy (t a) (t b) with lt|eq|gt
  · rw [min_eq_left lt.le]
    exact (ca.sub (cb.mono lt.le)).inv (la.sub (lb.lower lt))
      (by rw [sub_zero]; exact lc_val hN ha)
  · rw [min_eq_left eq.le]
    rw [← eq] at lb cb
    rw [← ea, ← eb] at hne
    exact (ca.sub cb).inv (la.sub lb) (lc_sub hN ha hb (ne_of_apply_ne _ hne)
      (fun e => hne (by rw [eq_neg_of_add_eq_zero_left e, X_neg hb]))
      (short_inj sa sb eq))
  · rw [min_eq_right gt.le]
    exact ((ca.mono gt.le).sub cb).inv ((la.lower gt).sub lb)
      (by rw [zero_sub, AbsoluteValue.map_neg]; exact lc_val hN hb)

theorem diff {M} [NeZero M] {u : Row M}
    (hN : p.val.Coprime N) (hM : p.val.Coprime M) (hv : v ≠ 0) (hu : u ≠ 0) :
    Clean p (min (t v) (t u)) (X v - X u) := by
  rw [show X v-X u = shift v-shift u from (sub_sub_sub_cancel_right ..).symm]
  exact ((series hN hv).1.mono (min_le_left ..)).sub ((series hM hu).1.mono (min_le_right ..))

theorem small (hN : p.val.Coprime N) (hv : v ≠ 0) :
    Clean p 0 (12 * X v) := by
  convert (((series hN hv).1.mono (t_nonneg v)).smul (.natCast p 12)).add one using 1
  ext z; simp [shift]; ring

theorem eis (hN : p.val.Coprime N) (hv : v ≠ 0) :
    Clean p (t v) (⇑E₄ * X v - (12:ℂ)⁻¹ • ⇑E₆) := by
  have h := (e4 p).mul (series hN hv).1
  rw [zero_add] at h
  convert h.add ((e46 p).mono ((t_le_half v).trans (by norm_num))) using 1
  ext z; simp [shift]; ring

end Clean

end OAI.NumberTheory.Transcendence.Modularity.Multiplier
