module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SimplicityInputs
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# ASD rigidity

A Hecke polynomial applied via Frobenius substitution controls denominators.
This property is stable under substituting a rational series integral at
the prime. Applying complex conjugation lets us detect the *whole* Hecke
polynomial (not just the part active on series modulo bounded series).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
namespace ASD
open scoped NNReal ComplexConjugate
open Filter
abbrev Val := Valuation ℂ ℝ≥0

structure Good (p : ℕ) (v : Val) : Prop where
  small : v p < 1
  unit {n : ℕ} (h : ¬p ∣ n) : v n = 1

open Cardinal in
lemma equiv_padic (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  have lo := continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]
  have hi : #ℚ_[p] ≤ 𝔠 := calc
    _ ≤ #(PadicSeq p) := mk_quotient_le
    _ ≤ #(ℕ → ℚ) := mk_le_of_injective Subtype.val_injective
    _ ≤ _ := by simp
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · simpa using (aleph0_lt_continuum.{0})
  apply Cardinal.eq.mp
  rw [mk_complex]
  refine le_antisymm (lo.trans
    (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)) ?_
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
    (max_le hi aleph0_lt_continuum.le)

lemma exists_good {p : ℕ} (hp : p.Prime) : ∃ v, Good p v := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e⟩ := equiv_padic p
  let v : Val := Valued.v.comap e.toRingHom
  have h (n : ℕ) : (v n : ℝ) = ‖(n : ℚ_[p])‖ := by
    change ‖e (n : ℂ)‖ = _
    rw [map_natCast]
    simpa using norm_algebraMap (PadicAlgCl p) (n : ℚ_[p])
  refine ⟨v, ?_, ?_⟩
  · exact NNReal.coe_lt_coe.mp ((h p).trans_lt Padic.norm_p_lt_one)
  · intro n hn
    apply NNReal.eq
    rw [h, NNReal.coe_one, Padic.norm_natCast_eq_one_iff]
    exact hp.coprime_iff_not_dvd.mpr hn

variable {p : ℕ} {v : Val}

lemma Good.conj (h : Good p v) : Good p (v.comap (starRingEnd ℂ)) where
  small := by simpa using h.small
  unit hn := by simpa using h.unit hn

lemma Good.inv (h : Good p v) {n : ℕ} (hn : ¬p ∣ n) : (n : ℂ)⁻¹ ∈ v.integer := by
  rw [v.mem_integer_iff, map_inv₀, h.unit hn, inv_one]

lemma mem_int {x : ℂ} (hx : IsIntegral ℤ x) : x ∈ v.integer :=
  (Valuation.integer.integers v).mem_of_integral (hx.tower_top)

lemma Good.isUnit (h : Good p v) {n : ℕ} (hn : ¬p ∣ n) : IsUnit (n : v.integer) := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, h.inv hn⟩, ?_⟩
  apply Subtype.ext
  simpa using mul_inv_cancel₀ (show (n : ℂ) ≠ 0 by
    exact_mod_cast show n ≠ 0 from fun he => hn (he ▸ dvd_zero _))

lemma pow_dvd_diff {R : Type*} [CommRing R] (hp : p.Prime)
    (hu : ∀ m : ℕ, ¬p ∣ m → IsUnit (m : R)) {x y : R}
    (h : (p : R) ∣ x - y) (n : ℕ) : (n : R) ∣ x ^ n - y ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz]
    by_cases hn : p ∣ n
    · obtain ⟨m, rfl⟩ := hn
      have hm : m < p * m := lt_mul_of_one_lt_left
        (Nat.pos_of_ne_zero (right_ne_zero_of_mul hz)) hp.one_lt
      rw [Nat.cast_mul, pow_mul', pow_mul']
      nth_rw 1 [← sub_add_cancel (x ^ m) (y ^ m)]
      refine hp.dvd_add_pow_sub_pow_of_dvd _ _ ?_ (mul_dvd_mul_left _ (ih m hm))
      apply dvd_trans _ (pow_dvd_pow _ hp.two_le)
      rw [sq]
      exact mul_dvd_mul (h.trans (sub_dvd_pow_sub_pow _ _ _)) (ih m hm)
    · exact (hu n hn).dvd

section Series

open PowerSeries hiding coeff
variable {R S : Type*} [CommRing R] [CommRing S]

lemma nat_dvd (Q : R⟦X⟧) (n : ℕ) :
    (n : R⟦X⟧) ∣ Q ↔ ∀ i, (n : R) ∣ Q.coeff i := by
  rw [← map_natCast (C (R := R))]
  constructor
  · rintro ⟨q, rfl⟩ i
    rw [coeff_C_mul]
    exact dvd_mul_right ..
  · intro h
    choose q hq using h
    refine ⟨mk q, ?_⟩
    ext i
    rw [coeff_C_mul, coeff_mk, hq]

lemma maps_agree {D : ℕ} {u : R} (hu : D * u = 1) {x : R}
    (hx : x ∈ Subring.closure {u}) (f g : R →+* S) : f x = g x := by
  induction hx using Subring.closure_induction with
  | mem _ h =>
    rw [Set.mem_singleton_iff.mp h]
    have h' (k : R →+* S) : D * k u = 1 := by simpa using congrArg k hu
    linear_combination g u * h' f - f u * h' g
  | zero => simp
  | one => simp
  | add _ _ _ _ h k => simp [h,k]
  | mul _ _ _ _ h k => simp [h,k]
  | neg _ _ h => simp [h]

lemma frobenius_map (hp : p.Prime) (hs : (p : S) = 0) {D : ℕ} {u : R} (hu : D * u = 1)
    (Q : R⟦X⟧) (hq : ∀ i, Q.coeff i ∈ Subring.closure {u}) (f : R →+* S) :
    (expand p hp.ne_zero Q).map f = (Q.map f)^p := by
  nontriviality S
  have : Fact p.Prime := ⟨hp⟩
  have : CharP S p := (CharP.charP_iff_prime_eq_zero hp).mpr hs
  have ht : (Q.map f).map (frobenius S p) = Q.map f := by
    ext i
    rw [coeff_map, coeff_map]
    exact maps_agree hu (hq i) ((frobenius S p).comp f) f
  have he : (expand p hp.ne_zero (Q.map f)).map (frobenius S p) = (Q.map f)^p :=
    MvPowerSeries.map_frobenius_expand p hp.ne_zero
  rw [map_expand, ← he, map_expand, ht]

lemma frobenius_dvd (hp : p.Prime) {D : ℕ} {u : R} (hu : D * u = 1)
    (Q : R⟦X⟧) (hq : ∀ i, Q.coeff i ∈ Subring.closure {u}) :
    (p : R⟦X⟧) ∣ expand p hp.ne_zero Q - Q^p := by
  let I := Ideal.span {(p : R)}
  let f := Ideal.Quotient.mk I
  have hk (x) : f x = 0 ↔ (p : R) ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hz : (p : R ⧸ I) = 0 := by rw [← map_natCast f, hk]
  rw [nat_dvd]
  intro i
  rw [← hk, ← coeff_map, map_sub, map_pow, frobenius_map hp hz hu Q hq, sub_self, map_zero]

lemma lift_series (Q : ℂ⟦X⟧) {D : ℕ} (hD : 0 < D)
    (hq : ∀ i, Q.coeff i ∈ Subring.closure {(D : ℂ)⁻¹})
    (hp : p.Prime) (hpD : ¬p ∣ D) (hv : Good p v) :
    ∃ q : (v.integer)⟦X⟧, q.map v.integer.subtype = Q ∧
      (p : (v.integer)⟦X⟧) ∣ expand p hp.ne_zero q - q^p := by
  let u : v.integer := ⟨_, hv.inv hpD⟩
  have hu : D * u = 1 := by
    apply Subtype.ext
    simp [u, hD.ne']
  have hl : Subring.closure {(D : ℂ)⁻¹} ≤
      (Subring.closure {u}).map v.integer.subtype :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr
      (Subring.mem_map.mpr ⟨u, Subring.subset_closure (Set.mem_singleton _), rfl⟩))
  choose a ha e using fun i => Subring.mem_map.mp (hl (hq i))
  refine ⟨mk a, ?_, frobenius_dvd hp hu _ (fun i => by simpa using ha i)⟩
  ext i
  rw [coeff_map, coeff_mk, e]

abbrev plug (q f : R⟦X⟧) : R⟦X⟧ := subst q f

lemma coeff_plug {q : R⟦X⟧} (h : constantCoeff q = 0) (f : R⟦X⟧) (i : ℕ) :
    (plug q f).coeff i = ∑ n ∈ Finset.range (i+1), f.coeff n * (q^n).coeff i := by
  rw [plug, coeff_subst' (HasSubst.of_constantCoeff_zero h)]
  apply finsum_eq_sum_of_support_subset
  intro n hn
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! he
  apply hn
  beta_reduce
  rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h) n) i he, smul_zero]

lemma dvd_twice {k : ℕ} (hk : k ≠ 0) (q : R⟦X⟧)
    (hd : (k : R⟦X⟧) ∣ expand k hk q - q ^ k) :
    (k : R⟦X⟧) ∣ expand (k*k) (mul_ne_zero hk hk) q - q ^ (k*k) := by
  have h1 := map_dvd (expand k hk) hd
  rw [map_natCast, map_sub, map_pow] at h1
  rw [expand_mul _ hk _ hk, pow_mul, ← sub_add_sub_cancel _ ((expand k hk q)^k)]
  exact dvd_add h1 (hd.trans (sub_dvd_pow_sub_pow ..))

lemma commutator (hp : p.Prime) (hv : Good p v)
    {F : ℂ⟦X⟧} (hf : ∀ n : ℕ, n * F.coeff n ∈ v.integer)
    {Q : ℂ⟦X⟧} (hq : constantCoeff Q = 0)
    {q : (v.integer)⟦X⟧} (he : q.map v.integer.subtype = Q)
    {k : ℕ} (hk : k ≠ 0)
    (hd : (p : (v.integer)⟦X⟧) ∣ expand k hk q - q^k) (i : ℕ) :
    (expand k hk (plug Q F)).coeff i - (plug Q (expand k hk F)).coeff i ∈ v.integer := by
  have hs : HasSubst Q := HasSubst.of_constantCoeff_zero hq
  have h1 : expand k hk (plug Q F) = plug (expand k hk Q) F := expand_subst k hk hs F
  have h2 : plug Q (expand k hk F) = plug (Q^k) F := by
    rw [plug, expand_apply, subst_comp_subst_apply (HasSubst.X_pow hk) hs,
      subst_pow hs, subst_X hs]
  rw [h1, h2, coeff_plug (by rw [constantCoeff_expand, hq]),
    coeff_plug (by rw [map_pow, hq, zero_pow hk]), ← Finset.sum_sub_distrib]
  apply sum_mem
  intro n _
  have hd' := pow_dvd_diff hp (fun m hm => by simpa using (hv.isUnit hm).map C) hd n
  obtain ⟨r, hr⟩ := (nat_dvd _ _).mp hd' i
  apply_fun v.integer.subtype at hr
  rw [← coeff_map, map_sub, map_pow, map_pow, map_pow, map_expand, he, map_mul,
    map_natCast] at hr
  rw [← mul_sub, ← map_sub, hr, ← mul_assoc, mul_comm _ (n : ℂ)]
  exact mul_mem (hf n) r.property

lemma plug_mem {F : ℂ⟦X⟧} (hf : ∀ n : ℕ, F.coeff n ∈ v.integer)
    {Q : ℂ⟦X⟧} (hq : constantCoeff Q = 0)
    {q : (v.integer)⟦X⟧} (he : q.map v.integer.subtype = Q) (i : ℕ) :
    (plug Q F).coeff i ∈ v.integer := by
  rw [coeff_plug hq]
  apply sum_mem
  intro n _
  rw [← he, ← map_pow, coeff_map]
  exact mul_mem (hf n) (Subtype.prop _)

end Series

def Bnd (v : Val) (x : ℕ → ℂ) : Prop := ∃ C, ∀ n, v (x n) ≤ C

namespace Bnd

variable {x y : ℕ → ℂ}

lemma integral (h : ∀ n, x n ∈ v.integer) : Bnd v x := ⟨1, h⟩

lemma const (a : ℂ) : Bnd v (fun _ => a) := ⟨v a, fun _ => le_rfl⟩

lemma congr (h : Bnd v x) (e : ∀ n, x n = y n) : Bnd v y := funext e ▸ h

lemma comp (h : Bnd v x) (s : ℕ → ℕ) : Bnd v (fun n => x (s n)) :=
  h.imp fun _ H n => H (s n)

lemma add (h : Bnd v x) (k : Bnd v y) : Bnd v (fun n => x n + y n) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := k
  exact ⟨max C D, fun n => (v.map_add _ _).trans (max_le_max (hC n) (hD n))⟩

lemma sub (h : Bnd v x) (k : Bnd v y) : Bnd v (fun n => x n - y n) := by
  obtain ⟨D,hD⟩ := k
  simp only [sub_eq_add_neg]
  exact h.add ⟨D, fun n => by simpa using hD n⟩

lemma mul (h : Bnd v x) (k : Bnd v y) : Bnd v (fun n => x n * y n) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := k
  exact ⟨C * D, fun n => by simpa using mul_le_mul' (hC n) (hD n)⟩

lemma scale (h : Bnd v x) (a : ℂ) : Bnd v (fun n => a * x n) := (const a).mul h

lemma of_scale {a : ℂ} (h : Bnd v (fun n => a * x n)) (ha : a ≠ 0) : Bnd v x :=
  (h.scale a⁻¹).congr fun _ => inv_mul_cancel_left₀ ha _

lemma of_shift (h : Bnd v (fun n => x (n+1))) : Bnd v x := by
  obtain ⟨C,hC⟩ := h
  refine ⟨max (v (x 0)) C, ?_⟩
  rintro (_ | n)
  · exact le_max_left _ _
  exact le_max_of_le_right (hC n)

lemma not_pow {a : ℂ} (ha : 1 < v a) : ¬ Bnd v (fun n => a ^ n) := by
  rintro ⟨C,hC⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ha
  exact hn.not_ge (by simpa using hC n)

end Bnd

lemma lucas {a b : ℂ} (hb : 1 < v b) (x : ℕ → ℂ)
    (h0 : x 0 = 1) (h1 : x 1 = a) (h2 : ∀ n, x (n+2) = a * x (n+1) - b * x n) :
    ¬ Bnd v (fun n => x (n+2) - b * x n) := by
  obtain ⟨r,s,hs,hp⟩ : ∃ r s : ℂ, r+s = a ∧ r*s = b := by
    obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (a^2 / 4 - b) (by decide : 0 < 2)
    exact ⟨a/2+d, a/2-d, by ring, by linear_combination -hd⟩
  subst hs hp
  have hr (n : ℕ) :
      r^(n+1) = x (n+1) - s * x n ∧ s^(n+1) = x (n+1) - r * x n := by
    induction n with
    | zero => simp [h0, h1]
    | succ n ih =>
      rw [h2, pow_succ, ih.1, pow_succ, ih.2]
      constructor <;> ring
  intro h
  have hy : Bnd v (fun n => r ^ n + s ^ n) := by
    apply Bnd.of_shift; apply Bnd.of_shift
    refine h.congr fun n => ?_
    rw [pow_succ, (hr n).1, pow_succ, (hr n).2, h2]
    ring
  apply Bnd.not_pow hb
  refine Bnd.of_scale (((hy.mul hy).sub (hy.comp (fun n => n+n))).congr
    (fun n => ?_)) (by norm_num : (2 : ℂ) ≠ 0)
  rw [pow_add, pow_add, mul_pow]
  ring

open PowerSeries hiding coeff

lemma coeff_log (f : Newform) (n : ℕ) : f.logSeries.coeff n = f.a n / n := coeff_mk ..

def op (f : Newform) (hp : p.Prime) (F : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  (p : ℂ) • F -
  f.a p • expand p hp.ne_zero F +
  f.eps p • expand (p*p) (mul_ne_zero hp.ne_zero hp.ne_zero) F

lemma op_coeff (f : Newform) (hp : p.Prime) (F : ℂ⟦X⟧) (n : ℕ) :
    (op f hp F).coeff (p*n) =
      p * F.coeff (p*n) - f.a p * F.coeff n +
        f.eps p * (expand p hp.ne_zero F).coeff n := by
  simp only [op, map_add, map_sub, coeff_smul, smul_eq_mul]
  rw [expand_mul _ hp.ne_zero _ hp.ne_zero, coeff_expand_mul, coeff_expand_mul]

lemma op_zero (f : Newform) (hp : p.Prime) (n : ℕ) :
    (op f hp f.logSeries).coeff (p*n) = 0 := by
  have pne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [op_coeff, coeff_log, coeff_log, Nat.cast_mul]
  have eq := f.prime_coeff hp n
  rw [show f.a (p*n) = _ from eq_sub_of_add_eq eq.symm]
  by_cases h : p ∣ n
  · obtain ⟨m,rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ hp.pos, Nat.cast_mul,
      coeff_expand_mul, coeff_log]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp
    ring
  · rw [ite_eq_right h, coeff_expand_of_not_dvd _ _ _ h]
    field_simp
    ring

lemma op_mem (f : Newform) (hp : p.Prime) (hv : Good p v)
    (ha : ∀ n, f.a n ∈ v.integer) (n : ℕ) :
    (op f hp f.logSeries).coeff n ∈ v.integer := by
  by_cases hd : p ∣ n
  · obtain ⟨m,rfl⟩ := hd
    rw [op_zero]
    exact zero_mem _
  simp only [op, map_add, map_sub, coeff_smul, smul_eq_mul]
  rw [expand_mul _ hp.ne_zero _ hp.ne_zero, coeff_expand_of_not_dvd _ _ _ hd,
    coeff_expand_of_not_dvd _ _ _ hd, mul_zero, mul_zero, add_zero, sub_zero,
    coeff_log, div_eq_mul_inv]
  exact mul_mem (natCast_mem _ _) (mul_mem (ha n) (hv.inv hd))

lemma plug_bnd (f : Newform) (hp : p.Prime) (hv : Good p v)
    (ha : ∀ n, f.a n ∈ v.integer)
    {Q : ℂ⟦X⟧} (hq : constantCoeff Q = 0)
    {q : (v.integer)⟦X⟧} (he : q.map v.integer.subtype = Q)
    (hd : (p : (v.integer)⟦X⟧) ∣ expand p hp.ne_zero q - q^p) :
    Bnd v (fun n => (op f hp (plug Q f.logSeries)).coeff n) := by
  have h0 := Bnd.integral (plug_mem (op_mem f hp hv ha) hq he)
  have hf (n : ℕ) : n * f.logSeries.coeff n ∈ v.integer := by
    by_cases hn : n = 0
    · simp [hn]
    rw [coeff_log, mul_div_cancel₀ _ (by exact_mod_cast hn)]
    exact ha n
  have h1 := Bnd.integral (commutator hp hv hf hq he hp.ne_zero hd)
  have h2 := Bnd.integral (commutator hp hv hf hq he _ (dvd_twice _ _ hd))
  refine ((h0.sub (h1.scale (f.a p))).add (h2.scale (f.eps p))).congr fun n => ?_
  let P : ℂ⟦X⟧ →ₐ[ℂ] ℂ⟦X⟧ := substAlgHom (HasSubst.of_constantCoeff_zero hq)
  have hplug (F : ℂ⟦X⟧) : plug Q F = P F := by
    exact (congrFun (coe_substAlgHom (HasSubst.of_constantCoeff_zero hq)) F).symm
  simp only [hplug, op, map_add, map_sub, map_smul, smul_eq_mul]
  ring

lemma eventually_not_dvd {n : ℕ} (hn : 0 < n) : ∀ᶠ p in atTop, ¬p ∣ n :=
  (eventually_gt_atTop n).mono fun _ h hd => h.not_ge (Nat.le_of_dvd hn hd)

lemma op_bnd [PrimeHeckeTheory] (f : Newform) {F : ℂ⟦X⟧} (hf : F ∈ f.substSpan) :
    ∀ᶠ p : ℕ in atTop, ∀ (hp : p.Prime) (v : Val), Good p v →
      Bnd v (fun n => (op f hp F).coeff n) := by
  induction hf using Submodule.span_induction with
  | mem F h =>
    obtain ⟨Q,hq,⟨D,hD,hDq⟩,rfl⟩ := h
    obtain ⟨M,hM,ha⟩ := PrimeHeckeTheory.clears f
    filter_upwards [eventually_not_dvd hD, eventually_not_dvd hM] with p hpD hpM hp v hv
    obtain ⟨q,he,hd⟩ := lift_series Q hD hDq hp hpD hv
    refine plug_bnd f hp hv (fun n => ?_) hq he hd
    have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [← inv_mul_cancel_left₀ hm (f.a n)]
    exact mul_mem (hv.inv hpM) (mem_int (ha n))
  | zero =>
    filter_upwards with p hp v hv
    simpa [op] using Bnd.const (v := v) 0
  | add F G _ _ ih ig =>
    filter_upwards [ih,ig] with p ih' ig' hp v hv
    refine ((ih' hp v hv).add (ig' hp v hv)).congr fun _ => ?_
    simp only [op, map_add, map_sub, coeff_smul, smul_eq_mul]
    ring
  | smul c F _ ih =>
    filter_upwards [ih] with p ih' hp v hv
    refine ((ih' hp v hv).scale c).congr fun _ => ?_
    simp only [op, map_smul, map_add, map_sub, smul_eq_mul]
    ring

lemma unit_eps (v : Val) (f : Newform) (t : ZMod f.level) (ht : f.eps t ≠ 0) :
    v (f.eps t) = 1 := by
  obtain ⟨u,rfl⟩ := MulChar.apply_ne_zero_iff.mp ht
  have hn : Fintype.card (ZMod f.level)ˣ ≠ 0 := Fintype.card_ne_zero
  apply (pow_eq_one_iff_of_nonneg (by positivity) hn).mp
  rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
      Units.val_one, map_one, map_one]

def seq (g : Newform) (p n : ℕ) : ℂ := g.logSeries.coeff (p^n)

lemma op_seq (f g : Newform) (hp : p.Prime) (n : ℕ) :
    (op f hp g.logSeries).coeff (p^(n+2)) =
      p * seq g p (n+2) - f.a p * seq g p (n+1) + f.eps p * seq g p n := by
  unfold seq
  rw [pow_succ', op_coeff, pow_succ', coeff_expand_mul]

lemma rec_seq (g : Newform) (hp : p.Prime) (n : ℕ) :
    p * seq g p (n+2) - g.a p * seq g p (n+1) + g.eps p * seq g p n = 0 := by
  rw [← op_seq _ _ hp, pow_succ', op_zero]

lemma seq_unbounded (g : Newform) (hp : p.Prime) (hv : Good p v)
    (hg : ¬p ∣ g.level) :
    ¬ Bnd v (fun n => p * seq g p (n+2) - g.eps p * seq g p n) := by
  have pne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : 1 < v (g.eps p / p) := by
    rw [map_div₀, unit_eps _ _ _ (g.eps_ne_zero hp hg)]
    exact (one_lt_div (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr pne))).mpr hv.small
  have h0 : seq g p 0 = 1 := by simp [seq, coeff_log, g.a_one]
  have h1 : seq g p 1 = g.a p / p := by simp [seq, coeff_log]
  intro h
  refine lucas hb (seq g p) h0 h1 (fun n => ?_) ?_
  · field_simp
    linear_combination rec_seq g hp n
  · refine Bnd.of_scale (h.congr fun n => ?_) pne
    field_simp

lemma seq_conj [PrimeHeckeTheory] (g : Newform) (hp : p.Prime)
    (hg : ¬p ∣ g.level) (n : ℕ) :
    conj (seq g p n) = (g.eps p)⁻¹ ^ n * seq g p n := by
  unfold seq
  rw [coeff_log, map_div₀, map_natCast, g.conj_ppow hp hg, mul_div_assoc]

lemma rigidity [PrimeHeckeTheory] (f g : Newform) (hp : p.Prime)
    (hf : ¬p ∣ f.level) (hg : ¬p ∣ g.level)
    (h : ∀ v : Val, Good p v →
      Bnd v (fun n => (op f hp g.logSeries).coeff n)) :
    f.a p = g.a p ∧ f.eps p = g.eps p := by
  obtain ⟨w,hw⟩ := exists_good hp
  have fe := f.eps_ne_zero hp hf
  have ge := g.eps_ne_zero hp hg
  let x n := p * seq g p (n+2) - f.a p * seq g p (n+1) + f.eps p * seq g p n
  have hx (v : Val) (hv : Good p v) : Bnd v x :=
    ((h v hv).comp (fun n => p^(n+2))).congr (op_seq f g hp)
  have h1 := hx w hw
  have h2 : Bnd w (fun n => conj (x n)) := hx _ hw.conj
  have hu : Bnd w (fun n => (g.eps p) ^ (n+2)) := by
    refine ⟨1, fun n => ?_⟩
    rw [map_pow, unit_eps w g _ ge, one_pow]
  have hn := seq_unbounded g hp hw hg
  have heq : f.eps p = g.eps p := by
    by_contra he
    apply hn
    refine Bnd.of_scale ((((hu.mul h2).scale (f.eps p)).sub (h1.scale (g.eps p))).congr
      fun n => ?_) (sub_ne_zero.mpr he)
    simp only [x, map_add, map_sub, map_mul, map_natCast, seq_conj g hp hg,
      PrimeHeckeTheory.conjugate f hp hf, f.eps_conj, pow_add, inv_pow]
    field_simp
    ring
  refine ⟨?_,heq⟩
  by_contra ne
  have hs : Bnd w (seq g p) := by
    apply Bnd.of_shift
    refine Bnd.of_scale (h1.congr fun n => ?_) (sub_ne_zero.mpr (Ne.symm ne))
    simp only [x, heq]
    linear_combination rec_seq g hp n
  exact hn (((hs.comp (fun n => n+2)).scale _).sub (hs.scale _))

public theorem assemblyStepASD [PrimeHeckeTheory] : ASDRigidity := by
  intro f g h
  apply PrimeHeckeTheory.strong
  filter_upwards [eventually_not_dvd f.positive, eventually_not_dvd g.positive,
    op_bnd f h] with p hf hg hb hp
  exact rigidity f g hp hf hg (hb hp)

end ASD
end OAI.NumberTheory.Transcendence.MixedTate.Modular
