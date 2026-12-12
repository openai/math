module

public import OAI.NumberTheory.Transcendence.TateAlgebra.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Division in the multivariate Tate and Washnitzer algebras

A special case of Weierstrass division. Also the coordinate-shear lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

variable {ι : Type*}

lemma mon_option {R : Type*} [CommMonoid R] (x : Option ι → R)
    (e : Option ι →₀ ℕ) :
    mon x e = x none ^ e none * mon (fun i => x (some i)) e.some :=
  Finsupp.prod_option_index _ _ (by simp) (by simp [pow_add])

lemma degree_option (e : Option ι →₀ ℕ) :
    Finsupp.degree e = e none + Finsupp.degree e.some :=
  Finsupp.sum_option_index e (fun _ n => n) (by simp) (by simp)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] {r : Radius}

namespace T

def term (d : ℕ) (e : Option ι →₀ ℕ) : T (Option ι) K r :=
  if d ≤ e none then X none ^ (e none - d) * rename some (mon X e.some) else 0

lemma term_bound (d : ℕ) (e : Option ι →₀ ℕ) :
    ‖term (K := K) (r := r) d e‖ ≤ (r : ℝ) ^ Finsupp.degree e * ((r : ℝ) ^ d)⁻¹ := by
  unfold term
  rw [degree_option, pow_add]
  split_ifs with h
  · refine (norm_mul_le ..).trans ((mul_le_mul
      (norm_pow_le ..) (norm_rename_le ..) (norm_nonneg _) (by positivity)).trans ?_)
    rw [norm_X, norm_mon, mul_right_comm ((r : ℝ) ^ e none), pow_sub₀ _ r.property.ne' h]
  · simp; have := r.property; positivity
/-- Quotient by the last variable to power d, discarding lower powers. -/
def shift (d : ℕ) : T (Option ι) K r →L[K] T (Option ι) K r :=
  lift (term_bound d)

lemma norm_shift (d : ℕ) (f : T (Option ι) K r) :
    ‖shift d f‖ ≤ ((r : ℝ) ^ d)⁻¹ * ‖f‖ := norm_lift_le _ _

omit [CompleteSpace K] in
lemma nth_bound (i : ℕ) (e : Option ι →₀ ℕ) :
    ‖(if e none = i then mon X e.some else 0 : T ι K r)‖ ≤
      (r : ℝ) ^ Finsupp.degree e * ((r : ℝ) ^ i)⁻¹ := by
  have := r.property
  split_ifs with h
  · rw [norm_mon, degree_option, pow_add, h, mul_right_comm, mul_inv_cancel₀ (by positivity),
      one_mul]
  · rw [norm_zero]; positivity

/-- Coefficient with respect to the last variable. -/
def nth (i : ℕ) : T (Option ι) K r →L[K] T ι K r :=
  lift (nth_bound i)

lemma decompose (d : ℕ) (f : T (Option ι) K r) :
    f = X none ^ d * shift d f +
      ∑ i ∈ Finset.range d, X none ^ i * rename some (nth i f) := by
  induction f using induction with
  | closed =>
    have := continuous_rename (K := K) (r := r) (@some ι)
    exact isClosed_eq continuous_id (by fun_prop)
  | add _ _ h h' =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm, ← h, ← h']
  | monomial a e =>
    simp only [map_smul, mul_smul_comm, shift, nth, lift_mon, term,
      apply_ite (rename some), map_zero, map_mon, rename_X,
      mul_ite, mul_zero, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
    rw [mon_option]
    rcases le_or_gt d (e none) with h|h
    · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
    · rw [ite_eq_right h.not_ge, ite_eq_left h, zero_add]

/-- Weierstrass division (existence) in a simple setup of a strict dominant term. -/
lemma divide {d : ℕ} {f : T (Option ι) K r}
    (h : ‖f - X none ^ d‖ < (r : ℝ) ^ d) (g : T (Option ι) K r) :
    ∃ q, ∃ b : ℕ → T ι K r,
      g = f * q + ∑ i ∈ Finset.range d, X none ^ i * rename some (b i) := by
  let e := f - X none ^ d
  have hr := pow_pos r.property d
  have hc : ContractingWith ⟨‖e‖ * ((r : ℝ) ^ d)⁻¹, by positivity⟩
      (fun z => g - e * shift d z) := by
    refine ⟨show ‖e‖ * _ < (1 : ℝ) by rwa [← div_eq_mul_inv, div_lt_one hr], ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_left, dist_eq_norm, dist_eq_norm, ← mul_sub, ← map_sub]
    change _ ≤ (‖e‖ * _) * _
    rw [mul_assoc]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (norm_shift ..) (norm_nonneg _))
  obtain ⟨z, hz, -⟩ := hc.exists_fixedPoint g (edist_ne_top _ _)
  refine ⟨shift d z, fun i => nth i z, ?_⟩
  rw [sub_eq_iff_eq_add.mp hz]
  rw [add_comm]
  nth_rw 2 [decompose d z]
  rw [← add_assoc, ← add_mul, show e + X none ^ d = f from sub_add_cancel ..]

end T

namespace W

/-- After lifting to slightly larger radii the term X^d strictly dominates. -/
def Dominant (f : W (Option ι) K) (d : ℕ) : Prop :=
  ∀ᶠ r in above, ∃ (hr : 1 < r), ∃ f', toW hr f' = f ∧
    ‖f' - T.X none ^ d‖ < (r : ℝ) ^ d

variable [Finite ι]

lemma Dominant.divide {f : W (Option ι) K} {d : ℕ}
    (h : Dominant f d) (g : W (Option ι) K) :
    ∃ q, ∃ b : ℕ → W ι K,
      g = f * q + ∑ i ∈ Finset.range d, X none ^ i * rename some (b i) := by
  obtain ⟨r, ⟨hr, f', rfl, hf⟩, _, g', rfl⟩ := (h.and (eventually_lift g)).exists
  obtain ⟨q,b,hg⟩ := T.divide hf g'
  refine ⟨toW hr q, fun i => toW hr (b i), ?_⟩
  rw [hg]
  simp only [map_add, map_sum, map_mul, map_pow, toW_X, rename_toW]

lemma divide_X_sub {a : K} (ha : ‖a‖ ≤ 1) (g : W (Option ι) K) :
    ∃ q, ∃ b : W ι K,
      g = (X none - algebraMap K _ a) * q + rename some b := by
  have h : Dominant (K := K) (ι := ι) (X none - algebraMap K _ a) 1 := by
    filter_upwards [gt_one] with r hr
    refine ⟨hr, T.X none - algebraMap K _ a, by simp, ?_⟩
    rw [pow_one, pow_one, sub_right_comm, sub_self, zero_sub, norm_neg, norm_algebraMap']
    exact ha.trans_lt hr
  obtain ⟨q,b,hg⟩ := h.divide g
  exact ⟨q,b 0, by simpa using hg⟩

end W
/-! ## Coordinate shears -/
omit [CompleteSpace K] in
instance : NormOneClass ↥(wash ι K) where
  norm_one := by rw [← W.norm_incl, map_one, norm_one]

namespace Shear

def wt (m : Option ι → ℕ) (e : Option ι →₀ ℕ) : ℕ :=
  e.sum (fun i d => m i * d)

lemma sepWeights (S : Finset (Option ι →₀ ℕ)) (s : Finset ι) :
    ∃ m : Option ι → ℕ, m none = 1 ∧ (∀ i, 1 < m (some i)) ∧
    ∀ a ∈ S, ∀ b ∈ S, wt m a = wt m b → ∀ i ∈ s, a (some i) = b (some i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun i => i.elim 1 (fun _ => 2), rfl, by simp, by simp⟩
  | @insert i _ _ ih =>
    obtain ⟨m,hm,hm',sep⟩ := ih
    let N := S.sup (wt m) + 1
    have bound (a) (ha : a ∈ S) : wt m a < N :=
      Nat.lt_succ_of_le (Finset.le_sup ha)
    let n j := m j + if j = some i then N else 0
    refine ⟨n, by simpa [n], fun j => (hm' j).trans_le (Nat.le_add_right ..), ?_⟩
    have eq (a) : wt n a = wt m a + N * a (some i) := by
      simp [wt, n, add_mul, Finsupp.sum, Finset.sum_add_distrib, ite_mul]
    intro a ha b hb e j hj
    have ei : a (some i) = b (some i) := by
      have hN : 0 < N := Nat.zero_lt_succ _
      simpa [eq, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (bound a ha),
        Nat.div_eq_of_lt (bound b hb)] using congrArg (· / N) e
    rw [eq, eq, ei] at e
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ei
    · exact sep a ha b hb (add_right_cancel e) j hj

lemma weights [Finite ι] (S : Finset (Option ι →₀ ℕ)) :
    ∃ m : Option ι → ℕ, m none = 1 ∧ (∀ i, 1 < m (some i)) ∧
    Set.InjOn (wt m) S := by
  let := Fintype.ofFinite ι
  obtain ⟨m,hm,hm',sep⟩ := sepWeights S Finset.univ
  refine ⟨m,hm,hm', fun a ha b hb e => ?_⟩
  have es : a.some = b.some := Finsupp.ext fun i =>
    sep a ha b hb e i (Finset.mem_univ _)
  ext (_|i)
  · have eq (a) : wt m a = m none * a none + a.some.sum (fun i d => m (some i) * d) :=
      Finsupp.sum_option_index a _ (by simp) (by simp [mul_add])
    rwa [eq, eq, hm, one_mul, one_mul, es, add_left_inj] at e
  · exact sep a ha b hb e i (Finset.mem_univ _)

section Lead

omit [CompleteSpace K]

def Lead (f : T (Option ι) K r) (d : ℕ) : Prop :=
  ‖f - T.X none ^ d‖ < (r : ℝ) ^ d

lemma xpow (d : ℕ) :
    ‖(T.X none ^ d : T (Option ι) K r)‖ ≤ (r : ℝ) ^ d :=
  (norm_pow_le ..).trans (by rw [T.norm_X])

lemma Lead.one : Lead (1 : T (Option ι) K r) 0 := by simp [Lead]

lemma Lead.bound {f : T (Option ι) K r} {d : ℕ} (h : Lead f d) :
    ‖f‖ ≤ (r : ℝ) ^ d := by
  rw [← sub_add_cancel f (T.X none ^ d)]
  exact (T.norm_add_le_max ..).trans (max_le (le_of_lt h) (xpow _))

lemma Lead.mul {f g : T (Option ι) K r} {d e : ℕ}
    (hf : Lead f d) (hg : Lead g e) : Lead (f * g) (d + e) := by
  unfold Lead
  rw [pow_add, pow_add, ← sub_add_sub_cancel _ (T.X none ^ d * g), ← sub_mul, ← mul_sub]
  have := r.property
  refine (T.norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
  · exact (norm_mul_le ..).trans_lt <|
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hf hg.bound (norm_nonneg _) (by positivity)
  · exact (norm_mul_le ..).trans_lt <|
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (xpow _) hg (norm_nonneg _) (by positivity)

variable {m : Option ι → ℕ}

lemma lead_mon {x : Option ι → T (Option ι) K r} (hx : ∀ i, Lead (x i) (m i))
    (e : Option ι →₀ ℕ) :
    Lead (mon x e) (wt m e) := by
  unfold wt
  induction e using Finsupp.induction_linear with
  | zero => simpa using (Lead.one (ι := ι) (K := K) (r := r))
  | add _ _ ih ih' =>
    rw [mon_add, Finsupp.sum_add_index' (by simp) (by simp [mul_add])]
    exact ih.mul ih'
  | single a n =>
    rw [mon_single, Finsupp.sum_single_index (by simp)]
    induction n with
    | zero => rw [pow_zero, mul_zero]; exact Lead.one
    | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul (hx a)

def vars (m : Option ι → ℕ) : Option ι → T (Option ι) K r
  | none => T.X none
  | some i => T.X (some i) + T.X none ^ m (some i)

lemma lead_vars (hm : m none = 1) (hm' : ∀ i, 1 < m (some i)) (hr : 1 < r)
    (i : Option ι) :
    Lead (vars (K := K) (r := r) m i) (m i) := by
  unfold Lead
  cases i with
  | none => simpa [vars, hm] using r.property
  | some i =>
    rw [vars, add_sub_cancel_right, T.norm_X]
    exact lt_self_pow₀ hr (hm' i)

end Lead

variable (m : Option ι → ℕ)

def pos : Option ι → W (Option ι) K
  | none => W.X none
  | some i => W.X (some i) + W.X none ^ m (some i)

def neg : Option ι → W (Option ι) K
  | none => W.X none
  | some i => W.X (some i) - W.X none ^ m (some i)

omit [CompleteSpace K] in
lemma pos_bound (i) : ‖pos (K := K) m i‖ ≤ 1 := by
  cases i with
  | none => exact (W.norm_X _).le
  | some i =>
    rw [pos]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      (W.norm_X _).le ((norm_pow_le ..).trans (by simp)))

omit [CompleteSpace K] in
lemma neg_bound (i) : ‖neg (K := K) m i‖ ≤ 1 := by
  cases i with
  | none => exact (W.norm_X _).le
  | some i =>
    rw [neg, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (W.norm_X _).le ?_)
    rw [norm_neg]
    exact (norm_pow_le ..).trans (by simp)

variable [Finite ι]

def equiv : W (Option ι) K ≃ₐ[K] W (Option ι) K :=
  .ofAlgHom (W.bind (pos_bound m)) (W.bind (neg_bound m))
    (AlgHom.ext (W.left_inverse (W.continuous_bind _) (W.continuous_bind _) <| by
      rintro (_|i) <;> simp [pos, neg]))
    (AlgHom.ext (W.left_inverse (W.continuous_bind _) (W.continuous_bind _) <| by
      rintro (_|i) <;> simp [pos, neg]))

omit [Finite ι] in
lemma wt_le {a b : ℝ} (ha : 0 ≤ a) (h : ∀ i, a ^ m i ≤ b)
    (e : Option ι →₀ ℕ) :
    a ^ wt m e ≤ b ^ Finsupp.degree e := by
  rw [wt, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (by intros; positivity) (fun i _ => ?_)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (h i) _

variable {R : Radius}

omit [CompleteSpace K] in
lemma select (hR : 1 < R) {f : T (Option ι) K R} (hf : f ≠ 0) :
    ∃ m : Option ι → ℕ, m none = 1 ∧ (∀ i, 1 < m (some i)) ∧
    ∃ e, 0 < ‖T.coeff e f‖ ∧ ∀ᶠ r : Radius in above,
      (∀ i, (r : ℝ) ^ m i ≤ R) ∧
      ∀ e' ≠ e, ‖T.coeff e' f‖ * (r : ℝ) ^ wt m e' <
        ‖T.coeff e f‖ * (r : ℝ) ^ wt m e := by
  obtain ⟨e₀,h₀⟩ : ∃ e₀, T.coeff e₀ f ≠ 0 := by
    by_contra! h
    exact hf (T.ext (by simp [h]))
  let c e := ‖T.coeff e f‖
  have p₀ : 0 < c e₀ := norm_pos_iff.mpr h₀
  have fin := Filter.eventually_cofinite.mp (f.decay.eventually (gt_mem_nhds p₀))
  let S := fin.toFinset
  have mem : e₀ ∈ S := fin.mem_toFinset.mpr (not_lt.mpr <|
    le_mul_of_one_le_right p₀.le (one_le_pow₀ hR.le))
  obtain ⟨m,hm,hm',hi⟩ := weights S
  obtain ⟨e,he,hmax⟩ := S.exists_max_image (fun e => toLex (c e, wt m e)) ⟨_,mem⟩
  replace hmax (e') (hs : e' ∈ S) :
      c e' < c e ∨ c e' = c e ∧ wt m e' ≤ wt m e :=
    Prod.Lex.le_iff.mp (hmax e' hs)
  have le : c e₀ ≤ c e := (hmax _ mem).elim le_of_lt (fun h => h.1.le)
  have p := p₀.trans_le le
  refine ⟨m,hm,hm',e,p,?_⟩
  let w (r : Radius) e := c e * (r : ℝ) ^ wt m e
  have ev (e) : Tendsto (fun r => w r e) above (𝓝 (c e)) :=
    (tendsto_const_nhds.mul (tendsto_coe.pow _)).trans (by simp)
  have hev : ∀ᶠ r in above, ∀ e' ∈ S, e' ≠ e → w r e' < w r e := by
    refine S.eventually_all.mpr fun e' he' => eventually_imp_distrib_left.mpr fun ne => ?_
    rcases hmax _ he' with h|⟨eq,h⟩
    · exact (ev e').eventually_lt (ev e) h
    · filter_upwards [gt_one] with r hr
      unfold w
      rw [eq]
      exact mul_lt_mul_of_pos_left
        (pow_lt_pow_right₀ hr (h.lt_of_ne <| fun E => ne (hi he' he E))) p
  have ev' : ∀ᶠ r : Radius in above, ∀ i, (r : ℝ) ^ m i ≤ R :=
    eventually_all.mpr fun i => (tendsto_coe.pow _).eventually (ge_mem_nhds (by rwa [one_pow]))
  filter_upwards [gt_one, ev', hev] with r hr hx hy
  refine ⟨hx, fun e' ne => ?_⟩
  by_cases hs : e' ∈ S
  · exact hy e' hs ne
  refine (mul_le_mul_of_nonneg_left (wt_le m r.property.le hx e') (norm_nonneg _)).trans_lt ?_
  exact (not_not.mp (mt fin.mem_toFinset.mpr hs)).trans_le
    (le.trans (le_mul_of_one_le_right p.le (one_le_pow₀ hr.le)))

lemma norm_sum_lt {I A : Type*} [NormedAddCommGroup A] [IsUltrametricDist A]
    {f : I → A} {a : A} (hs : HasSum f a) {c : ℝ} (hc : 0 < c)
    (hf : ∀ i, ‖f i‖ < c) : ‖a‖ < c := by
  have cl : IsClosed {x : A | ‖x‖ < c} := by
    simpa [Metric.ball] using IsUltrametricDist.isClosed_ball (0 : A) c
  refine cl.mem_of_tendsto hs (Eventually.of_forall fun s => ?_)
  exact Finset.sum_induction _ (fun x => ‖x‖ < c)
    (fun _ _ hx hy => (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hy))
    (by simpa) (fun _ _ => hf _)

end Shear

open Shear

lemma W.exists_dominant [Finite ι] {f : W (Option ι) K} (hf : f ≠ 0) :
    ∃ (σ : W (Option ι) K ≃ₐ[K] W (Option ι) K) (b : K) (d : ℕ),
      W.Dominant (b • σ f) d := by
  classical
  obtain ⟨R,hR,g,rfl⟩ := (W.eventually_lift f).exists
  obtain ⟨m,hm,hm',e,p,ev⟩ := select hR (f := g) (by rintro rfl; exact hf (map_zero _))
  refine ⟨equiv m, (T.coeff e g)⁻¹, wt m e, ?_⟩
  filter_upwards [gt_one, ev] with r hr ⟨h,hmax⟩
  have lead := lead_vars (K := K) hm hm' hr
  have hy i := (lead i).bound.trans (h i)
  refine ⟨hr, (T.coeff e g)⁻¹ • T.eval hy g, ?_, ?_⟩
  · rw [map_smul]
    refine congrArg _ (W.bind_toW (pos_bound m) hR hr hy ?_ g).symm
    rintro (_|i) <;> simp [vars, pos]
  have hs := T.hasSum_map (T.eval hy) (T.continuous_eval _) g
  simp only [T.eval_X] at hs
  refine norm_sum_lt ((hs.const_smul _).sub (hasSum_ite_eq' e _)) (pow_pos r.property _) fun a => ?_
  by_cases he : e = a
  · subst a
    rw [ite_eq_left rfl, inv_smul_smul₀ (norm_pos_iff.mp p)]
    exact lead_mon lead e
  rw [ite_eq_right he, sub_zero, norm_smul, norm_inv, inv_mul_lt_iff₀ p, norm_smul]
  exact (mul_le_mul_of_nonneg_left (lead_mon lead a).bound (norm_nonneg _)).trans_lt (hmax a (Ne.symm he))

end OAI.NumberTheory.Transcendence.TateAlgebra
