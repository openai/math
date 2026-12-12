module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScalarScales
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Good scales

As in the papers: successive misses would repeatedly pin down
one root.

This builds on the proof of the return bounds.
Also influenced by the prior proofs of related bounds
in OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Transfer and OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.Finish.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights

open Real Filter Polynomial Arith
open scoped _root_.Topology

variable {p : Option Nat.Primes}
variable {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

private theorem liouville (f : L →+* completedAt p) {x : L} (hx : x ≠ 0) :
    exp (-((minpoly ℚ x).natDegree * height x)) ≤ ‖f x‖ := by
  have h := (Emb.ofCompleted _ f).le_abv hx
  rw [← Emb.norm_cHom, Emb.cHom_ofCompleted] at h
  exact h

public theorem separate_numbers (f : L →+* completedAt p) {x y : L} (hne : x ≠ y)
    {d e a b : ℝ} (hd : (minpoly ℚ x).natDegree ≤ d) (he : (minpoly ℚ y).natDegree ≤ e)
    (ha : height x ≤ a) (hb : height y ≤ b) :
    exp (-(d * e * (log 2 + (a + b)))) ≤ dist (f x) (f y) := by
  rw [dist_eq_norm, ← map_sub]
  refine le_trans ?_ (liouville f (sub_ne_zero.mpr hne))
  rw [exp_le_exp, neg_le_neg_iff]
  have d0 := le_trans (Nat.cast_nonneg _) hd
  have e0 := le_trans (Nat.cast_nonneg _) he
  apply mul_le_mul _ _ (height_nonneg _) (mul_nonneg d0 e0)
  · have h := jointDegree_sub_le (Set.finite_range (fun _ : Unit => x))
      (Set.finite_range (fun _ => y))
    simp only [jointDegree_const] at h
    exact le_trans (by exact_mod_cast h) (mul_le_mul hd he (Nat.cast_nonneg _) d0)
  · exact (height_sub_le x y).trans (add_le_add le_rfl (add_le_add ha hb))

-- Also for p alone see OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.Window.cast_lower
public theorem cast_liouville {z : ℤ} {M : ℝ} (hz : z ≠ 0)
    (hb : ‖z‖ ≤ exp M) :
    exp (-M) ≤ ‖(z : completedAt p)‖ := by
  have h := liouville (algebraMap ℚ (completedAt p)) (Int.cast_ne_zero (α := ℚ).mpr hz)
  have : 1 ≤ ‖z‖ := by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hz
  erw [map_intCast, height_intCast, max_eq_right this, show minpoly ℚ (z : ℚ) = _ from
    minpoly.eq_X_sub_C ℚ (z : ℚ),
    natDegree_X_sub_C, Nat.cast_one, one_mul] at h
  apply le_trans _ h
  exact exp_le_exp.mpr (neg_le_neg ((log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one this)).mpr hb))

/-- A nearby root when the value is small. -/
public theorem near_root {F : Type} [NormedField F] [IsAlgClosed F] (P : F[X]) (z : F)
    {M T d : ℝ} (hT : 0 ≤ T) (hd : P.natDegree ≤ d)
    (hl : exp (-M) ≤ ‖P.leadingCoeff‖)
    (hv : ‖P.eval z‖ < exp (-(M + d * T))) :
    ∃ x, P.IsRoot x ∧ dist z x < exp (-T) := by
  by_contra! h
  have h' := Curves.DiskEstimates.norm_eval_ge (IsAlgClosed.splits P) (exp_pos _).le
    (fun x hx => h _ (mem_roots'.mp hx).2)
  apply not_lt.mpr h' (hv.trans_le _)
  rw [neg_add, exp_add, ← exp_nat_mul, mul_neg]
  gcongr

private theorem cost_int_root {P : ℤ[X]} (hP : P ≠ 0) {d : ℝ}
    (hd : P.natDegree ≤ d) (hb : ∀ i, ‖P.coeff i‖ ≤ exp d)
    {x : L} (hx : aeval x P = 0) :
    (minpoly ℚ x).natDegree ≤ d ∧ height x ≤ log 2 + d := by
  let Q := P.map (algebraMap ℤ L)
  have hinj := FaithfulSMul.algebraMap_injective ℤ L
  have hQ : Q ≠ 0 := by
    intro h
    exact hP (map_injective _ hinj (h.trans (Polynomial.map_zero _).symm))
  have hr : Q.IsRoot x := by
    rw [aeval_def, ← eval_map] at hx
    exact hx
  have hc : Q.coeff = fun i => (P.coeff i : L) := by ext; simp [Q]
  constructor
  · have h := minpoly_degree_root_le hQ hr
    rw [hc, jointDegree_intCast, one_mul] at h
    exact le_trans (Nat.cast_le.mpr (h.trans (natDegree_map_le ..))) hd
  · apply (height_root_le hQ hr).trans
    apply add_le_add le_rfl
    apply (projectiveHeight_le_affineHeight _).trans
    rw [hc]
    exact affineHeight_intCast_le L ((Nat.cast_nonneg _).trans hd) hb

private noncomputable abbrev A (p : Option Nat.Primes) := algebraicClosure ℚ (completedAt p)

private structure Hit (z : completedAt p) (K : ℝ) (x : A p) : Prop where
  degree : (minpoly ℚ x).natDegree ≤ K ^ eighth
  ht : height x ≤ log 2 + K ^ eighth
  close : dist z x ≤ exp (-(K ^ (1 / 2 : ℝ)))

private theorem hits (z : completedAt p) :
    ∀ᶠ K in atTop, ¬ Clear z K → ∃ x, Hit z K x := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), show ∀ᶠ K : ℝ in atTop,
    K ^ eighth + K ^ eighth * K ^ (1 / 2 : ℝ) < K ^ (1 - eighth) by
      scl unfold [eighth] only] with K hK hlarge
  simp only [Clear, not_forall, not_lt]
  rintro ⟨P, hP, hd, hc, hv⟩
  have hp : 0 < P.supNorm := lt_of_le_of_ne P.supNorm_nonneg
    (Ne.symm (mt P.supNorm_eq_zero_iff.mp hP))
  have hb i := (P.le_supNorm i).trans ((log_le_iff_le_exp hp).mp hc)
  let Q := P.map (algebraMap ℤ (completedAt p))
  have hl : exp (-(K ^ eighth)) ≤ ‖Q.leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ _)]
    exact cast_liouville (leadingCoeff_ne_zero.mpr hP) (hb P.natDegree)
  rw [aeval_def, ← eval_map] at hv
  obtain ⟨w, hw, hc'⟩ := near_root Q z (Real.rpow_nonneg hK _)
    (le_trans (Nat.cast_le.mpr (natDegree_map_le ..)) hd)
    hl (hv.trans_lt (exp_lt_exp.mpr (neg_lt_neg hlarge)))
  have he : aeval w P = 0 := by rw [aeval_def, ← eval_map]; exact hw
  have ha : IsAlgebraic ℚ w :=
    IsAlgebraic.extendScalars (FaithfulSMul.algebraMap_injective ℤ ℚ) ⟨P, hP, he⟩
  let x : A p := ⟨w, mem_algebraicClosure_iff.mpr ha⟩
  have hx : aeval x P = 0 := by
    apply (algebraMap (A p) (completedAt p)).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact he
  obtain ⟨hd', hh⟩ := cost_int_root hP hd hb hx
  exact ⟨x, hd', hh, hc'.le⟩

private theorem pin (z : completedAt p) :
    ∀ᶠ K in atTop, ∀ x y, Hit z K x → Hit z (K * 2) y → x = y := by
  suffices ∀ᶠ K : ℝ in atTop,
      exp (-(K ^ (1 / 2 : ℝ))) + exp (-((K*2) ^ (1 / 2 : ℝ))) <
      exp (-(K ^ eighth * (K*2) ^ eighth *
        (log 2 + ((log 2 + K ^ eighth) + (log 2 + (K*2) ^ eighth))))) by
    filter_upwards [this] with K h x y hx hy
    by_contra hne
    have hsep := separate_numbers (algebraMap (A p) (completedAt p)) hne
      hx.degree hy.degree hx.ht hy.ht
    exact (not_lt.mpr hsep) ((dist_triangle _ z _).trans_lt
      ((add_le_add ((dist_comm _ _).trans_le hx.close) hy.close).trans_lt h))
  scl unfold [eighth] only

private theorem result (p : Option Nat.Primes) : GoodScales (completedAt p) := by
  intro z hz
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  suffices ∃ᶠ n : ℕ in atTop, Clear z (2 ^ n) by
    obtain ⟨g, hg, h⟩ := extraction_of_frequently_atTop
      (this.and_eventually (ht.eventually (eventually_ge_atTop 2)))
    exact ⟨⟨_, fun n => (h n).2, ht.comp hg.tendsto_atTop⟩, fun n => ⟨g n, rfl⟩,
      fun _ _ hh => pow_lt_pow_right₀ one_lt_two (hg hh), fun n => (h n).1⟩
  intro hall
  obtain ⟨n₀, h⟩ := ((hall.and (ht.eventually (hits z))).and
    (ht.eventually (pin z))).exists_forall_of_atTop
  have hhit n hn := (h n hn).1.2 (h n hn).1.1
  obtain ⟨x, hx⟩ := hhit n₀ le_rfl
  have he n (hn : n₀ ≤ n) : Hit z (2 ^ n) x := by
    induction n, hn using Nat.le_induction with
    | base => exact hx
    | succ n hn ih =>
      obtain ⟨y, hy⟩ := hhit _ (Nat.le_succ_of_le hn)
      rwa [(h n hn).2 x y ih (by rwa [← pow_succ])]
  have heq : z = x := by
    have ht' : Tendsto (fun n : ℕ => exp (-(((2 : ℝ)^n) ^ (1 / 2 : ℝ)))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_rpow_atTop (by norm_num)).comp ht))
    refine dist_le_zero.mp (ge_of_tendsto ht' ?_)
    exact eventually_atTop.mpr ⟨n₀, fun n hn => (he n hn).close⟩
  exact hz (heq.symm ▸ mem_algebraicClosure_iff.mp x.2)

public theorem Scalar.of_prerequisites : Scalar where
  root_height _ hne ha _ hx :=
    ⟨(root_bounds hne ha hx).1, (root_bounds hne ha hx).2.2.trans_eq (add_comm _ _)⟩
  arch := result none
  padic p hp := result (some ⟨p, hp.out⟩)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights
