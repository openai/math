module

public import OAI.NumberTheory.Transcendence.Modularity.Descent.Local
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Fourier
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.QC
public import OAI.NumberTheory.Transcendence.Modularity.Multiplier.Spec
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.KTArithmetic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Descent

open Filter
open scoped Classical

open Arith Arith.Local
open Nat (Primes)

open UpperHalfPlane GLq Classicality
open Function.Periodic
open MixedTate.Modular (HasQ)

variable {p q : Primes}

namespace Config

variable (D : Config p)

/-- The target coefficients. -/
def coeff : ArithmeticFunction ℂ :=
  euler (fun q => D.t q) (fun q => D.d q)

/-- Target function. -/
def F : ℍ → ℂ := series D.coeff

lemma coeff_one : D.coeff 1 = 1 := euler_one ..

lemma integral (n) : ∃ z : ℤ, (z : ℂ) = D.coeff n :=
  ⟨_, map_euler D.t D.d (Int.castRingHom ℂ) n⟩

lemma recurs : Recurs D.coeff (fun q => D.a q) 1 := by
  filter_upwards [D.S.finite_toSet.compl_mem_cofinite] with q h
  intro n
  have hq : q ∉ D.S := h
  simpa only [coeff, Pi.one_apply, mul_one, show D.t q = _ from ite_eq_right hq,
    show D.d q = _ from ite_eq_right hq, Int.cast_natCast] using
    euler_hecke (fun q => (D.t q : ℂ)) (fun q => (D.d q : ℂ)) q n

open scoped ComplexConjugate

private lemma split {t d : ℝ} (h : t ^ 2 ≤ 4*d) :
    ∃ α : ℂ, (t : ℂ) = α + conj α ∧ (d : ℂ) = α * conj α ∧ ‖α‖ = √d := by
  let α : ℂ := ⟨t / 2, √(4*d - t^2) / 2⟩
  have nm : Complex.normSq α = d := by
    rw [Complex.normSq_mk]
    linear_combination Real.sq_sqrt (sub_nonneg.mpr h) / 4
  exact ⟨α, by apply Complex.ext <;> simp [α], by rw [Complex.mul_conj, nm],
    by rw [Complex.norm_def, nm]⟩

lemma local_bound (q) (k : ℕ) :
    ‖eulerCoeff (D.t q : ℂ) (D.d q : ℂ) k‖ ≤ (k+1 : ℝ) * √(q.val)^k := by
  have hasse : (D.t q : ℝ) ^ 2 ≤ 4 * D.d q := by
    unfold t d
    split
    · simp
    · exact_mod_cast D.hasse q (by assumption)
  obtain ⟨α, ht, hd, ha⟩ := split hasse
  push_cast at ht hd
  have h : ‖α‖ ≤ √(q.val) := by
    rw [ha]
    unfold d
    split <;> simp
  rw [ht, hd]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eulerCoeff_succ_split]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_pow, RCLike.norm_conj]
    apply (add_le_add (mul_le_mul h ih (norm_nonneg _) (by positivity)) (pow_le_pow_left₀
      (norm_nonneg _) h _)).trans
    push_cast
    exact le_of_eq (by ring)

lemma bound {n : ℕ} (hn : n ≠ 0) :
    ‖D.coeff n‖ ≤ n.divisors.card * √(n : ℝ) := by
  rw [coeff, euler_prod _ _ hn, norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun q _ => D.local_bound q _)).trans
  apply le_of_eq
  rw [Finset.prod_mul_distrib, Nat.card_divisors hn, ← prod_eulerSupport, Nat.cast_prod]
  congr 1
  · simp
  apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr _ |>.symm
  rw [← sq, ← Finset.prod_pow]
  simp_rw [pow_right_comm _ _ 2, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact_mod_cast (prod_pow_eulerSupport hn).symm

lemma growth : D.coeff =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, hC⟩ := CurvePeriods.Pair.KT.tau_pow_bound 6
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C / c^6))] with n hn hh
  rw [Real.norm_of_nonneg (by positivity)]
  apply (D.bound hn.ne').trans
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity)
  rw [mul_pow, show Real.sqrt n ^ 6 = (n : ℝ)^3 by
    rw [show 6 = 2*3 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
  rw [div_le_iff₀ (by positivity)] at hh
  apply (mul_le_mul_of_nonneg_right ((hC _ hn.ne').trans
    (mul_le_mul_of_nonneg_right hh (by positivity))) (by positivity)).trans
  exact le_of_eq (by ring)

lemma hasQ : HasQ 1 D.F D.coeff := by
  intro z
  apply Summable.hasSum
  have h : ‖qParam 1 z‖ < 1 := by simpa using norm_qParam_lt_one 1 z
  apply Summable.of_norm_bounded_eventually_nat
    (summable_pow_mul_geometric_of_norm_lt_one 1 h).norm
  filter_upwards [D.growth.bound zero_lt_one] with n hn
  rw [Real.norm_of_nonneg (by positivity), one_mul] at hn
  simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg (qParam 1 z ^ n))

lemma width : Width 1 D.F := ⟨by decide, D.coeff, by simpa using D.hasQ⟩

lemma Q_nat (n : ℕ) : Q n D.F = D.coeff n := by
  simpa using Q_eq_of_hasQ (N := 1) (f := D.F) (c := D.coeff) (by simpa using D.hasQ) (by decide) n

lemma Q_nonpos {r : ℚ} (h : r ≤ 0) : Q r D.F = 0 := by
  rcases h.lt_or_eq with h|rfl
  · exact D.width.regular.Q_neg h
  simpa using D.Q_nat 0

end Config

lemma ev_ordq (y : Ifd) : ∀ᶠ q in cofinite, ordq q (y q) = 0 := by
  filter_upwards [y.2] with q h
  exact (ordq_zero ..).mpr ((mem_Ostar ..).mp h)

namespace Config

variable (D : Config p)

lemma finite_local (y : Ifd) :
    Function.HasFiniteMulSupport (fun q => D.localW q (y q)) :=
  (ev_ordq y).mono fun _ => D.localW_unit

lemma Q_pos {x : ℚˣ} (hx : 0 < x.val) :
    Q x.val D.F = x.val * ∏ᶠ q, D.localW q (Ifd.rat x q) := by
  by_cases h : ∃ n : ℕ, x.val = n
  · obtain ⟨n, hn⟩ := h
    have h0 : n ≠ 0 := by rintro rfl; simp at hn
    have ord q : ordq q (Ifd.rat x q) = n.factorization q.val := by
      simp [ordq_def, hn, Padic.valuation_natCast, Nat.factorization_def _ q.prop]
    rw [hn, D.Q_nat, coeff, euler_prod _ _ h0, Rat.cast_natCast,
      finprod_eq_prod_of_mulSupport_subset (s := eulerSupport n)]
    · have pf : ∏ q ∈ eulerSupport n, (q.val : ℂ) ^ n.factorization q.val = n := by
        exact_mod_cast prod_pow_eulerSupport h0
      rw [← pf, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q _
      have ne : (q.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
      simp [localW, sphW, ord]
      field_simp
    · intro q hq
      exact mem_eulerSupport.mpr fun h => hq (D.localW_unit (by simp [ord, h]))
  have : ∃ q, ordq q (Ifd.rat x q) < 0 := by
    by_contra! e
    have hxO : Af.rat x.val ∈ Af.O := (Af.mem_O _).mpr fun q => by
      simpa using (le_ordq ..).mp (e q)
    obtain ⟨z, hz⟩ := (Af.rat_mem_O _).mp hxO
    have hz0 : 0 ≤ z := by exact_mod_cast show 0 ≤ (z : ℚ) from hz.symm ▸ hx.le
    apply h
    exact ⟨z.toNat, hz.symm.trans (by exact_mod_cast (Int.toNat_of_nonneg hz0).symm)⟩
  obtain ⟨q, hq⟩ := this
  rw [finprod_eq_zero _ q (by rw [localW, sphW, ite_eq_right hq.not_ge]) (D.finite_local _), mul_zero]
  exact not_ne_iff.mp (fun h' => h (by simpa using D.width.support h'))

end Config

/-! ## Adelic realization of the packets -/

lemma realize_whitt [Packets] [Bridge] [ProductTheory] [Whittaker] [QC.API]
    (e : Entry) (H : (q : Primes) → Subgroup (GLq q)) (w : (q : Primes) → GLq q → ℂ)
    (hw : ∀ q, InModel (e.loc q) (H q) (w q))
    (hae : ∀ᶠ q in cofinite, H q = K q ∧ w q 1 = 1) :
    ∃ f ∈ QC e.wt,
      (∀ g k : GLAd, (∀ q, k q ∈ H q) → f (g*k) = f g) ∧
      ∀ (g : GLAd) (x : ℚˣ), 0 < x.val →
        Q x.val (f g) = x.val * ∏ᶠ q, w q (a q (Ifd.rat x q) * g q) := by
  have loc q : ∃ y ∈ (e.loc q).Fixed (H q),
      ∀ h, e.L q ((e.loc q).ρ h y) = w q h := by
    obtain ⟨t, ht, _, v, hv, h⟩ := hw q
    simp_rw [h]
    exact e.isWhitt_image (.refl _) ht hv
  choose u hu eq using loc
  have ae : ∀ᶠ q in cofinite, u q ∈ (e.loc q).Fixed (K q) ∧ e.L q (u q) = 1 := by
    filter_upwards [hae] with q h
    exact ⟨h.1 ▸ hu q, by rw [← h.2, ← eq, map_one]; rfl⟩
  obtain ⟨v, hp, ew⟩ := e.fourier u ae
  refine ⟨_, (e.realize v).prop, ?_, ?_⟩
  · intro g k hk
    rw [← QC.val_ρ, ← e.realize.map_ρ, e.gl.mem_Fixed.mp (hp.fixed hu) k ((R.mem_box ..).mpr hk)]
  · intro g x hx
    rw [QC.API.Q_realize e v g x.val hx, ← e.W_apply, ew]
    congr 1
    refine finprod_congr (fun q => ?_)
    rw [eq, RestrictedProduct.mul_apply, GLAd.a_apply]
    rw [show Units.mk0 x.val hx.ne' = x from Units.ext rfl]

local notation "Cf" => Modularity.Q

variable {D : Config p} {n : ℕ}

def Supported (U : Finset Primes) (k : GLAd) : Prop :=
  k ∈ GLAd.K ∧ ∀ q ∉ U, k q = 1

def Config.level [Whittaker] (D : Config p) (U : Finset Primes) (q : Primes) :=
  Kp q (if q ∈ U then 1 else D.depth q)

def Config.Invariant [Whittaker] (D : Config p) (U : Finset Primes) (f : GLAd → ℍ → ℂ) : Prop :=
  ∀ g k : GLAd, (∀ q, k q ∈ D.level U q) → f (g*k) = f g

namespace Stage

variable (s : Stage D n)

/-- At an intermediate level, a family with testing Fourier coefficients. -/
def Tracks [Whittaker] (U : Finset Primes) (w : ℕ) (G : ℍ → ℂ) : Prop :=
  Regular G ∧ ∃ f : s.I → GLAd → ℍ → ℂ,
    (∀ i, f i ∈ QC ((s.e i).wt + w)) ∧
    (∀ i, D.Invariant U (f i)) ∧
    ∀ k, Supported U k → ∀ r,
      s.Matches (Cf r G) (fun i => Cf r (f i k))

lemma Matches.finprod {s : Stage D n} {ι : Type*} (a : ι → ℂ) (b : ι → s.I → ℂ)
    (h : ∀ q, s.Matches (a q) (b q))
    (ha : Function.HasFiniteMulSupport a)
    (hb : ∀ i, Function.HasFiniteMulSupport (fun q => b q i)) :
    s.Matches (∏ᶠ q, a q) (fun i => ∏ᶠ q, b q i) := by
  let u : Set ι := Function.mulSupport a ∪ ⋃ i, Function.mulSupport (fun q => b q i)
  have hf : u.Finite := Set.Finite.union ha (Set.finite_iUnion hb)
  apply (Matches.prod hf.toFinset a b h).congr
  · exact (finprod_eq_prod_of_mulSupport_subset _ fun _ hq => hf.mem_toFinset.mpr (.inl hq)).symm
  · intro i
    exact (finprod_eq_prod_of_mulSupport_subset _ fun _ hq =>
      hf.mem_toFinset.mpr (.inr (Set.mem_iUnion.mpr ⟨i, hq⟩))).symm

def Z : ℂ := ∏ q ∈ s.Q, s.z q

lemma support_z : Function.mulSupport s.z ⊆ (s.Q : Set Primes) :=
  fun _ h => by_contradiction (fun hq => h (ite_eq_right hq))

variable [Whittaker]

lemma matches_product {w : (q : Primes) → s.I → GLq q → ℂ} (hw : ∀ q, s.LocalSystem q (w q))
    {k : GLAd} (hk : Supported s.Q k) (x : ℚˣ) (hx : 0 < x.val) :
    s.Matches (s.Z * Cf x.val D.F)
      (fun i => x.val * ∏ᶠ q, w q i (a q (Ifd.rat x q) * k q)) := by
  let y := Ifd.rat x
  have fw i : Function.HasFiniteMulSupport (fun q => w q i (a q (y q) * k q)) := by
    change ∀ᶠ q in cofinite, w q i (a q (y q) * k q) = 1
    filter_upwards [ev_ordq y, s.Q.finite_toSet.compl_mem_cofinite] with q hy hq
    rw [hk.2 q hq, mul_one]
    exact (hw q).unit hq _ hy i
  rw [D.Q_pos hx]
  by_cases h : ordq p (y p) = 0
  · have int : Integral p (x.val : ℂ) := by
      rw [Integral, pnorm_def, map_ratCast, ← map_ratCast (algebraMap ℚ_[p] (Qpbar p)),
        norm_algebraMap']
      simpa [y] using ((ordq_zero ..).mp h).le
    have fz : Function.HasFiniteMulSupport s.z := s.Q.finite_toSet.subset s.support_z
    rw [mul_left_comm, Z, ← finprod_eq_prod_of_mulSupport_subset _ s.support_z,
      ← finprod_mul_distrib fz (D.finite_local y)]
    exact (s.matches_base int).mul (Matches.finprod _ _
      (fun q => (hw q).compat _ _ ((GLAd.mem_K _).mp hk.1 q) (hk.2 q))
      ((fz.union (D.finite_local y)).subset (Function.mulSupport_mul ..)) fw)
  · refine s.matches_zero.congr ?_ ?_
    · rw [finprod_eq_zero _ p ((D.localW_depleted D.p_mem _).trans (ite_eq_right h))
        (D.finite_local y), mul_zero, mul_zero]
    · intro i
      rw [finprod_eq_zero _ p _ (fw i), mul_zero]
      rw [hk.2 p (fun hp => s.not_mem_S hp D.p_mem), mul_one, (hw p).depleted D.p_mem, ite_eq_right h]

lemma initial [Packets] [Bridge] [ProductTheory] [Theory] [Weighted] [QC.API] :
    s.Tracks s.Q 0 (s.Z • D.F) := by
  choose w hw using fun q => s.exists_local q (fun g => by
    obtain ⟨b, hb, k, hk, e⟩ := iwasawa q g
    exact ⟨⟨_, hb⟩, ⟨_, hk⟩, e⟩)
  have hae i : ∀ᶠ q in cofinite, D.level s.Q q = K q ∧ w q i 1 = 1 := by
    filter_upwards [D.S.finite_toSet.compl_mem_cofinite, s.Q.finite_toSet.compl_mem_cofinite]
      with q h hq
    change q ∉ D.S at h
    change q ∉ s.Q at hq
    exact ⟨by rw [Config.level, ite_eq_right hq, Config.depth, ite_eq_right h, Kp_zero],
      by simpa using (hw q).unit hq 1 (ordq_one _) i⟩
  choose f hf hi coeff using fun i => realize_whitt (s.e i) (D.level s.Q) _
    (fun q => (hw q).inModel i) (hae i)
  refine ⟨D.width.regular.smul _, f, hf, hi, fun k hk r => ?_⟩
  rw [map_smul, smul_eq_mul]
  rcases le_or_gt r 0 with h|h
  · rw [D.Q_nonpos h, mul_zero]
    exact s.matches_zero.congr rfl fun i => (QC.Q_nonpos (hf i) k h).symm
  exact (s.matches_product hw hk (Units.mk0 r h.ne') h).congr rfl
    fun i => (coeff i k (Units.mk0 r h.ne') h).symm

end Stage

/-! ## Removing auxiliary level, one prime at a time -/

open Multiplier

def liftRep (a : TraceIndex q) : GLAd := GLAd.single q a.out.val

lemma Supported.mul_liftRep {U : Finset Primes} {k} (h : Supported U k) (a : TraceIndex q) :
    Supported (insert q U) (k * liftRep a) := by
  refine ⟨mul_mem h.1 ((GLAd.single_mem_K ..).mpr a.out.prop), fun l hl => ?_⟩
  rw [Finset.mem_insert, not_or] at hl
  simp [liftRep, hl.1, h.2 l hl.2]

lemma trace_apply {j H h} (hm : TraceTo p q j H h) {U} (hq : q ∉ U)
    {k} (hk : Supported U k) [Fintype (TraceIndex q)] :
    ∑ a : TraceIndex q, h (k * liftRep a) = H := by
  rw [← hm.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  have eq : k * liftRep a = liftRep a * k := RestrictedProduct.ext _ _ fun l => by
    rcases eq_or_ne l q with rfl|ne
    · simp [hk.2 _ hq]
    · simp [liftRep, ne]
  rw [eq, hm.inv _ _ hk.1 (by rw [hk.2 _ hq]; exact one_mem _)]
  rfl

section

variable {U : Finset Primes}

def tr (q : Primes) [Fintype (TraceIndex q)] (f : GLAd → ℍ → ℂ) :=
  ∑ a : TraceIndex q, fun g => f (g * liftRep a)

lemma tr_mem {w : ℕ} {f} (hf : f ∈ QC w) (q : Primes) [Fintype (TraceIndex q)] :
    tr q f ∈ QC w :=
  sum_mem fun _ _ => QC.translate hf _

variable [Whittaker]

lemma Config.level_le : D.level U q ≤ K q := Kp_le ..

lemma tr_invariant [Fintype (TraceIndex q)] {f} (hf : D.Invariant (insert q U) f) :
    D.Invariant U (tr q f) := by
  intro g k hk
  rw [tr, Finset.sum_apply, Finset.sum_apply]
  let x : K q := ⟨_, D.level_le (hk q)⟩
  refine Fintype.sum_equiv (MulAction.toPerm x) _ _ (fun a => ?_)
  let b := x • a
  have aux : b.out.val⁻¹ * (k q * a.out.val) ∈ Kp q 1 := by
    have e : (↑b.out : TraceIndex q) = ↑(x * a.out) := by
      change _ = x • (↑a.out : TraceIndex q)
      exact b.out_eq.trans (congrArg (x • ·) a.out_eq.symm)
    have mem := QuotientGroup.eq.mp e
    exact mem
  change f (g * k * liftRep a) = f (g * liftRep b)
  rw [mul_assoc, ← mul_inv_cancel_left (liftRep b) (k * liftRep a), ← mul_assoc]
  apply hf
  intro l
  rcases eq_or_ne l q with rfl|ne
  · simpa [liftRep, Config.level] using aux
  · simpa [liftRep, ne, Config.level] using hk l

lemma mul_invariant {j H h} (hm : TraceTo p q j H h) {f} (hf : D.Invariant (insert q U) f) :
    D.Invariant (insert q U) (h*f) := by
  intro g k hk
  have kg : k ∈ GLAd.K := (GLAd.mem_K _).mpr fun l => D.level_le (hk l)
  rw [Pi.mul_apply, hf _ _ hk, hm.inv _ _ kg (by simpa [Config.level] using hk q)]
  rfl

end

lemma trace_finite (q : Primes) : Finite (TraceIndex q) := by
  -- as in Aut/JL/Counts
  have := (co_K q).compactSpace
  have := QuotientGroup.discreteTopology (N := (Kp q 1).subgroupOf (K q))
    ((co_Kp q 1).isOpen.preimage continuous_subtype_val)
  exact finite_of_compact_of_discrete

namespace Stage

variable {s : Stage D n}

lemma matches_mulled {G} {f : s.I → ℍ → ℂ} (hG : Regular G) (hf : ∀ i, Regular (f i))
    (hm : ∀ r, s.Matches (Cf r G) (fun i => Cf r (f i)))
    {h} (hr : Regular h) (hi : ∀ r, Integral p (Cf r h)) (r) :
    s.Matches (Cf r (h*G)) (fun i => Cf r (h*f i)) := by
  let u := (hr.finite_support r).toFinset
  have hu t (ht : t ≤ r) (hn : Cf t h ≠ 0) : t ∈ u :=
    (hr.finite_support r).mem_toFinset.mpr ⟨ht, hn⟩
  rw [hr.Q_mul hG r u hu]
  simp_rw [fun i => hr.Q_mul (hf i) r u hu]
  exact Matches.sum _ _ _ fun t => (s.matches_base (hi _)).mul (hm _)

variable [Whittaker] [QC.API] {U : Finset Primes}

lemma Tracks.step {w G} (t : s.Tracks (insert q U) w G) (hq : q ∉ U)
    {j H h} (hm : TraceTo p q j H h) :
    s.Tracks U (w + j) (H * G) := by
  have := trace_finite q
  let := Fintype.ofFinite (TraceIndex q)
  obtain ⟨rG, f, hf, hi, matchall⟩ := t
  have rH : H ∈ regularAlgebra := by
    rw [← hm.trace]
    exact sum_mem fun a _ => hm.regular _
  refine ⟨Regular.mul rH rG, fun i => tr q (h * f i), fun i => ?_,
    fun i => tr_invariant (mul_invariant hm (hi i)), fun k hk r => ?_⟩
  · rw [← add_assoc]
    exact tr_mem (QC.API.mul_mem hm.toMultiplier (hf i)) _
  · rw [← trace_apply hm hq hk, Finset.sum_mul, map_sum]
    simp only [tr, Finset.sum_apply, map_sum, Pi.mul_apply]
    refine Matches.sum _ _ _ fun a => matches_mulled rG
      (fun i => QC.regular (hf i) _) (matchall _ (hk.mul_liftRep a))
      (hm.regular _) (hm.integral _ (hk.mul_liftRep a).1) _

lemma Tracks.finish {w G} (t : s.Tracks U w G)
    {j} {H : Primes → ℍ → ℂ} (hm : ∀ l ∈ U, ∃ h, TraceTo p l j (H l) h) :
    s.Tracks ∅ (w + U.card*j) ((∏ l ∈ U, H l) * G) := by
  induction U using Finset.induction generalizing w G with
  | empty => simpa using t
  | @insert l U hl ih =>
    obtain ⟨h, hh⟩ := hm l (by simp)
    rw [Finset.prod_insert hl, mul_comm (H l), mul_assoc, Finset.card_insert_of_notMem hl,
      add_mul, one_mul, add_comm (_*_), ← add_assoc]
    exact ih (t.step hl hh) fun l hl => hm l (Finset.mem_insert_of_mem hl)

end Stage

lemma Stage.large (s : Stage D n) (hq : q ∈ s.Q) : 2 < q.val := by
  have pp : 2 < p.val ^ 2 := by nlinarith [p.prop.two_le]
  by_contra! h
  exact q.prop.ne_one ((s.congr q hq).eq_of_lt_of_lt (h.trans_lt pp) (by omega))

lemma Stage.gap_norm (s : Stage D n) (q) :
    pnorm p ((s.rep none).gap q) = ‖D.x.gap q‖ := by
  rw [rep, s.target, GR.gap_map, GR.gap_map, pnorm_oToC]
  exact norm_algebraMap_zp_integers ..

open ModularForm

/-- Traced down to a uniform level. -/
lemma Config.complete [Packets] [Bridge] [ProductTheory] [Theory]
    [Weighted] [Whittaker] [QC.API] [TraceTheorem] (D : Config p) :
    ∃ B cost : ℕ, ∀ {n} (s : Stage D n), ∃ z : ℂ,
      1 ≤ pnorm p z * (p.val : ℝ)^cost ∧
      s.Tracks ∅ (12*B) (z • (discriminant ^ B * D.F)) := by
  obtain ⟨c, b, hc, _, works⟩ := TraceTheorem.exists_trace p
  have cost : ∃ r, 1 ≤ pnorm p ((c : ℂ) * 2 * 2) * (p.val : ℝ)^r := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (1 / pnorm p ((c : ℂ) * 2 * 2))
      (show 1 < (p.val : ℝ) by exact_mod_cast p.prop.one_lt)
    exact ⟨r, (div_le_iff₀' ((pnorm p).pos (by simp [hc.ne']))).mp hr.le⟩
  obtain ⟨r, hr⟩ := cost
  refine ⟨b * D.m, (r + D.C*2) * D.m, fun {n} s => ?_⟩
  have h := s.initial.finish (fun q hq => works q (s.large hq) (D.ne_p (s.not_mem_S hq)))
  rw [zero_add, Finset.prod_smul, Finset.prod_const, ← pow_mul, s.card,
    mul_comm D.m, mul_assoc, smul_mul_smul_comm, Stage.Z, ← Finset.prod_mul_distrib] at h
  refine ⟨_, ?_, h⟩
  rw [map_prod, pow_mul, ← s.card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.one_le_prod₀ fun q hq => ?_
  rw [Stage.z, ite_eq_left hq, pow_add, pow_mul]
  apply (one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (s.gap q hq) (n := 2))).trans
  simp only [map_mul, map_pow, s.gap_norm, pnorm_other_prime (D.ne_p (s.not_mem_S hq))]
  exact le_of_eq (by ring)

/-! ## Interpolation and classicality -/

lemma Config.Q_wanted (D : Config p) (B x j : ℕ) :
    wanted D.coeff B x j =
      (x : ℂ)^(2+12*B) * Cf j (discriminant ^ B * D.F) := by
  have disc : HasQ 1 discriminant (fun n => (qExpansion 1 discriminant).coeff n) :=
    MixedTate.Modular.qSum one_pos (by simp) CuspForm.discriminant
  have has : HasQ 1 (discriminant ^ B * D.F) (fun n =>
      (qExpansion 1 discriminant ^ B * PowerSeries.mk D.coeff).coeff n) := by
    induction B with
    | zero => simpa using D.hasQ
    | succ b ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact (hasQ_mul disc ih).congr (fun n => (PowerSeries.coeff_mul _ _ _).symm)
  rw [wanted]
  congr 1
  rw [← Nat.cast_one (R := ℝ)] at has
  simpa using (Q_eq_of_hasQ has one_pos j).symm

namespace Config

variable [Whittaker] (D : Config p)

def N : ℕ := ∏ q ∈ D.S, q.val ^ (D.depth q)

lemma N_ne : D.N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.prop.ne_zero

lemma congruence {k} (hk : k ∈ GLAd.Kp D.N) (q) : k q ∈ D.level ∅ q := by
  have h := (GLAd.mem_Kp ..).mp hk q
  rw [level, ite_eq_right (Finset.notMem_empty _)]
  refine Kp_anti q ?_ h
  by_cases hq : q ∈ D.S
  · exact (q.prop.pow_dvd_iff_le_factorization D.N_ne).mp (Finset.dvd_prod_of_mem _ hq)
  · simp [depth, hq]

end Config

namespace Stage

variable {s : Stage D n}

def lin (s : Stage D n) (f : s.I → ℂ) := ∑ i, ιp p (s.c i) * f i

lemma Matches.estimate {y : ℂ} {f} (h : s.Matches y f) :
    pnorm p (s.lin f - y) * (p.val : ℝ) ^ (n^9996) ≤ 1 := by
  obtain ⟨v, hv, rfl, hf⟩ := h
  obtain ⟨t, ht⟩ := (s.tests_mem v).mp hv
  rw [pnorm_def, map_sub, norm_sub_rev, lin, map_sum]
  simp only [map_mul, ← hf, ← ht, oToC_apply, RingEquiv.symm_apply_apply]
  exact s.interp t

lemma Matches.divide {y z : ℂ} {f} (h : s.Matches (z * y) f)
    {cost L : ℕ} (hz : 1 ≤ pnorm p z * (p.val : ℝ)^cost)
    (low : cost + L ≤ n^9996) :
    pnorm p (z⁻¹ * s.lin f - y) ≤ (p.val : ℝ)⁻¹ ^ L := by
  have ne : z ≠ 0 := by rintro rfl; norm_num at hz
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  rw [inv_pow, ← one_div (_ ^ L), le_div_iff₀ (by positivity)]
  apply le_trans (le_mul_of_one_le_left (mul_nonneg ((pnorm p).nonneg _) (by positivity)) hz)
  rw [mul_mul_mul_comm, ← map_mul, mul_sub, mul_inv_cancel_left₀ ne, ← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp.le low) ((pnorm p).nonneg _)).trans
    h.estimate

lemma approximant [Whittaker] [QC.API] {B cost k : ℕ} {z : ℂ}
    (t : s.Tracks ∅ (12*B) (z • (discriminant ^ B * D.F)))
    (hz : 1 ≤ pnorm p z * (p.val : ℝ)^cost)
    (weight : ∀ x : ℕ, x ≡ 1 [MOD p.val ^ k] →
      s.Matches ((x : ℂ)^2) (fun i => (x : ℂ) ^ (s.e i).wt))
    {W L : ℕ}
    (high : (3*n^10000 + 2) + 12*B ≤ W)
    (low : cost + L ≤ n^9996) :
    ∃ h ∈ columns D.N W, ∀ x : ℕ, x ≡ 1 [MOD p.val ^ k] →
      ∀ j, pnorm p (h x j - wanted D.coeff B x j) ≤ (p.val : ℝ)⁻¹ ^ L := by
  obtain ⟨_, f, hf, hi, hmatch⟩ := t
  have : NeZero D.N := ⟨D.N_ne⟩
  let g i (x j : ℕ) := (x : ℂ)^((s.e i).wt+12*B) * Cf j (f i 1)
  have hg i : g i ∈ columns D.N W := by
    refine QC.API.columns ⟨_, hf i⟩ ?_ ?_
    · rw [Rep.mem_Fixed]
      exact fun l hl => Subtype.ext (funext fun a => hi i a l (D.congruence hl))
    · obtain ⟨_, _⟩ := s.weight i
      unfold Entry.wt
      omega
  refine ⟨z⁻¹ • ∑ i, ιp p (s.c i) • g i,
    Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (hg i)), ?_⟩
  intro x hx j
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine Matches.divide (s := s) (f := fun i => g i x j) ?_ hz low
  have e := hmatch 1 ⟨one_mem _, fun _ _ => rfl⟩ j
  rw [map_smul, smul_eq_mul] at e
  rw [D.Q_wanted, mul_left_comm, pow_add]
  simp only [g, pow_add]
  exact ((weight x hx).mul (s.matches_base ((Integral.natCast p x).pow _))).mul e

end Stage

/-- Tradeoff exponents via the cutoff n^d ≤ m < (n+1)^d. -/
private lemma cutoff (B c : ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n)
    (d a b : ℕ) (ha : a < d*21) (hb : d*20 < b) :
    ∀ᶠ m : ℕ in atTop, ∃ n, P n ∧
      3*n^a + 2 + 12*B ≤ m^21 ∧ c + m^20 ≤ n^b := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  let L := k + c + 5 + 12*B + 2^(d*20)
  have : 0 ≤ (2 : ℕ)^(d*20) := Nat.zero_le _
  filter_upwards [eventually_ge_atTop (L^d)] with m hm
  have ex : ∃ i, m < (L+i+1)^d :=
    ⟨m, by exact lt_of_lt_of_le (by omega : m < L+m+1) (Nat.le_self_pow (by omega) _)⟩
  obtain ⟨n, hn, hlo, hhi⟩ : ∃ n, L ≤ n ∧ n^d ≤ m ∧ m < (n+1)^d := by
    refine ⟨L + Nat.find ex, by omega, ?_, Nat.find_spec ex⟩
    cases e : Nat.find ex with
    | zero => simpa
    | succ i =>
      exact not_lt.mp (Nat.find_min ex (by omega : i < Nat.find ex))
  have pos : 1 ≤ n := by omega
  refine ⟨n, hk n (by omega), ?_, ?_⟩
  · calc
      _ ≤ (3 + (2 + 12*B))*n^a := by
        rw [add_mul, add_assoc]
        exact Nat.add_le_add_left (le_mul_of_one_le_right zero_le (one_le_pow₀ pos)) _
      _ ≤ n^(a+1) := by rw [pow_succ']; gcongr; omega
      _ ≤ n^(d*21) := Nat.pow_le_pow_right pos ha
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hlo _
  · calc
      _ ≤ c*n^(d*20) + ((2*n)^d)^20 :=
        Nat.add_le_add (le_mul_of_one_le_right zero_le (one_le_pow₀ pos))
          (Nat.pow_le_pow_left (hhi.le.trans (Nat.pow_le_pow_left (by omega) _)) _)
      _ ≤ n^(d*20+1) := by
        rw [← pow_mul, mul_pow, ← add_mul, pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.pow_le_pow_right pos hb

lemma approx [FrobeniusDensity] [Packets] [Bridge] [ProductTheory] [GLq.Theory]
    [Weighted] [Whittaker] [QC.API] [TraceTheorem] (D : Config p)
    (h : ∀ᶠ n in atTop, Nonempty (Stage D n)) :
    Approx D.coeff p (ιp p) := by
  obtain ⟨k, hk⟩ := D.matches_weight
  obtain ⟨B, cost, hc⟩ := D.complete
  refine ⟨B, k, D.N, D.N_ne, ?_⟩
  filter_upwards [cutoff B cost h 490 10000 9996 (by decide) (by decide)] with m hm
  obtain ⟨n, ⟨s⟩, high, low⟩ := hm
  obtain ⟨z, hz, t⟩ := hc s
  exact Stage.approximant t hz (hk s) high low

theorem Criterion.assemblyStep [FrobeniusDensity] [Packets] [Bridge] [ProductTheory]
    [GLq.Theory] [Weighted] [Whittaker] [QC.API] [TraceTheorem] [Classicality.Criterion] :
    Criterion where
  solve D h := by
    obtain ⟨f, hf⟩ := Classicality.Criterion.fromApprox (D.coeff.map_zero)
      D.coeff_one D.integral D.growth D.recurs (approx D h)
    exact ⟨MixedTate.Modular.Weight.two f, hf⟩

end OAI.NumberTheory.Transcendence.Modularity.Descent
