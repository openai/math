module

public import OAI.NumberTheory.Transcendence.Arith.Local.Action
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Ax approximation theorem and invariants of completed fields

An orbit of `n` points of diameter ≤ ε is approximated by an invariant point, with error
≤ ε times `p ^ (p / (p - 1) ^ 2)`. The classical elementary argument uses roots of
divided derivatives to lower `n`. We phrase this for isometric actions on algebraically
closed ultrametric extensions of ℚₚ (does not require completeness).

In particular, the invariants in ℂₚ under the absolute Galois group of an intermediate
field equal its completion.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local

open Polynomial MulAction

section Budget

variable (p : ℕ)

/-- Accumulated valuation loss after `k` levels. -/
private def loss (k : ℕ) : ℝ := p / (p - 1 : ℝ)^2 * (1 - 1 / (p : ℝ) ^ k)

private def budget (n : ℕ) : ℝ := (p : ℝ) ^ loss p (Nat.log p n)

variable [hp : Fact p.Prime]

private lemma loss_mono : Monotone (loss p) := by
  have : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  intro _ _ h
  unfold loss
  gcongr
  exact this.le

private lemma budget_mono : Monotone (budget p) :=
  fun _ _ h => Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_lt.le)
    (loss_mono p (Nat.log_mono_right h))

private lemma one_le_budget (n : ℕ) : 1 ≤ budget p n := by
  simpa [budget, loss] using budget_mono p (Nat.zero_le n)

private lemma budget_le (n : ℕ) :
    budget p n ≤ (p : ℝ) ^ (p / (p - 1 : ℝ)^2) := by
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_lt.le) ?_
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

private lemma loss_succ (k : ℕ) :
    loss p (k + 1) = 1 / ((p - 1 : ℝ) * p ^ k) + loss p k := by
  have : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  unfold loss
  rw [pow_succ]
  field_simp
  ring

/-- Choose the order of a divided derivative. Passing from degree `n` to `m` costs a factor
`c` paid for by the ratio of budgets. Unless `n` is a power of `p`, we can choose `m` so
`n.choose m` is a unit. -/
private lemma exists_step {n : ℕ} (hn : 1 < n) :
    ∃ m c, 0 < m ∧ m < n ∧ 1 ≤ c ∧
      ‖(n.choose m : ℚ_[p])‖ * c ^ m = 1 ∧ c * budget p m ≤ budget p n := by
  by_cases h : ∀ i ∈ Finset.Icc 1 (n - 1), p ∣ n.choose i
  swap
  · push Not at h
    obtain ⟨m, hm, h⟩ := h
    rw [Finset.mem_Icc] at hm
    have hmn : m < n := by omega
    refine ⟨m, 1, hm.1, hmn, le_rfl, ?_, ?_⟩
    · rw [one_pow, mul_one, Padic.norm_natCast_eq_one_iff]
      exact hp.out.coprime_iff_not_dvd.mpr h
    · simpa only [one_mul] using budget_mono p hmn.le
  obtain ⟨k, rfl⟩ : ∃ k, n = p ^ (k + 1) := by
    have he := Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (p := p)
      (zero_lt_one.trans hn) (fun i hi => Nat.modEq_zero_iff_dvd.mpr (h i hi))
    generalize multiplicity p n = k at he
    cases k with
    | zero => rw [pow_zero] at he; omega
    | succ k => exact ⟨k, he⟩
  clear h
  have hp1 := hp.out.one_lt
  have hpR : 1 < (p : ℝ) := by exact_mod_cast hp1
  have hkm : p ^ k < p ^ (k + 1) := pow_lt_pow_right₀ hp1 (by omega)
  let m := p ^ (k + 1) - p ^ k
  have hm : 0 < m := Nat.sub_pos_of_lt hkm
  have hmn : m < p ^ (k + 1) := Nat.sub_lt (by positivity) (by positivity)
  refine ⟨m, (p : ℝ) ^ (1 / (m : ℝ)), hm, hmn, Real.one_le_rpow hpR.le (by positivity), ?_, ?_⟩
  · rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.choose_pos hmn.le).ne'),
      Padic.valuation_natCast, ← Nat.factorization_def _ hp.out, Nat.choose_symm hkm.le,
      Nat.factorization_choose_prime_pow hp.out hkm.le (by positivity), Nat.factorization_pow,
      Finsupp.smul_apply, hp.out.factorization_self,
      ← Real.rpow_mul_natCast (by positivity),
      div_mul_cancel₀ _ (by positivity)]
    simp [show (p : ℝ) ≠ 0 by positivity]
  · unfold budget
    rw [← Real.rpow_add (by positivity), Nat.log_pow hp1, loss_succ]
    refine Real.rpow_le_rpow_of_exponent_le hpR.le (add_le_add ?_ ?_)
    · rw [Nat.cast_sub hkm.le]
      simp [pow_succ', sub_mul]
    · exact loss_mono p (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hm.ne' hmn))

end Budget

section Polynomial

variable {K : Type*} [NormedField K]

public lemma exists_root_norm_sub_le {f : K[X]} (hf : f.Splits) (hd : 0 < f.natDegree)
    {x : K} {ε : ℝ} (hε : 0 ≤ ε) (h : ‖f.eval x‖ ≤ ‖f.leadingCoeff‖ * ε ^ f.natDegree) :
    ∃ y, f.IsRoot y ∧ ‖x - y‖ ≤ ε := by
  classical
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hd
  obtain ⟨y, hy, hmin⟩ := f.roots.toFinset.exists_min_image (fun y => ‖x - y‖)
    (Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp
      (hf.natDegree_eq_card_roots ▸ hd)))
  refine ⟨y, (mem_roots hf0).mp (Multiset.mem_toFinset.mp hy), ?_⟩
  rw [hf.eval_eq_prod_roots x, norm_mul] at h
  have hpos : 0 < ‖f.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hf0)
  have hle := Multiset.prod_map_le_prod_map₀ (fun _ => ‖x - y‖)
    (fun z => NormedField.toMulRingNorm K (x - z)) (fun _ _ => norm_nonneg _)
    (fun z hz => hmin z (Multiset.mem_toFinset.mpr hz))
  rw [Multiset.map_const', Multiset.prod_replicate, ← hf.natDegree_eq_card_roots,
    f.roots.prod_hom' (NormedField.toMulRingNorm K) (fun z => x - z)] at hle
  exact le_of_pow_le_pow_left₀ hd.ne' hε (hle.trans (le_of_mul_le_mul_left h hpos))

variable [IsUltrametricDist K]

private lemma norm_taylor_prod {x : K} {ε : ℝ} (hε : 0 ≤ ε) (S : Finset K)
    (hS : ∀ z ∈ S, ‖x - z‖ ≤ ε) (k : ℕ) :
    ‖(taylor x (∏ z ∈ S, (X - C z))).coeff k‖ * ε ^ k ≤ ε ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [coeff_one]
  | @insert z S hz ih =>
    specialize ih (fun w hw => hS w (Finset.mem_insert_of_mem hw))
    rw [Finset.prod_insert hz, Finset.card_insert_of_notMem hz, taylor_mul, map_sub, taylor_X,
      taylor_C, add_sub_assoc, ← map_sub, add_mul, coeff_add]
    refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max ..)
      (pow_nonneg hε _)).trans ?_
    rw [max_mul_of_nonneg _ _ (pow_nonneg hε _)]
    apply max_le
    · cases k with
      | zero => simpa using pow_nonneg hε (S.card + 1)
      | succ k =>
        rw [coeff_X_mul, pow_succ, pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih k) hε
    · rw [coeff_C_mul, norm_mul, mul_assoc, pow_succ']
      exact mul_le_mul (hS z (Finset.mem_insert_self ..)) (ih k) (by positivity) hε

end Polynomial

section Descent

variable {G K : Type*} [Group G]

private lemma orbit_root_small [Field K] [MulSemiringAction G K] {f : K[X]}
    (hf : f ≠ 0) (hG : ∀ g : G, f.map (MulSemiringAction.toRingHom G K g) = f)
    {x : K} (hx : f.IsRoot x) :
    (orbit G x).Finite ∧ (orbit G x).ncard ≤ f.natDegree := by
  classical
  have h : orbit G x ⊆ ↑f.roots.toFinset := by
    rintro _ ⟨g, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hf]
    change f.eval ((MulSemiringAction.toRingHom G K g) x) = 0
    rw [← hG g, eval_map_apply, hx.eq_zero, map_zero]
  refine ⟨f.roots.toFinset.finite_toSet.subset h, (Set.ncard_le_ncard h).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact f.roots.toFinset_card_le.trans (card_roots' _)

private lemma orbit_hasse_fixed [Field K] [MulSemiringAction G K]
    {x : K} (hx : (orbit G x).Finite) (k : ℕ) (g : G) :
    let f := ∏ z ∈ hx.toFinset, (X - C z)
    (hasseDeriv k f).map (MulSemiringAction.toRingHom G K g) = hasseDeriv k f := by
  intro f
  let i := MulSemiringAction.toRingHom G K g
  have hf : f.map i = f := by
    unfold f
    rw [Polynomial.map_prod]
    have h (a : G) (z) (hz : z ∈ hx.toFinset) : a • z ∈ hx.toFinset := by
      rw [hx.mem_toFinset] at *
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a*b, mul_smul ..⟩
    refine Finset.prod_bij' (fun z _ => g • z) (fun z _ => g⁻¹ • z)
      (h g) (h g⁻¹) (fun _ _ => inv_smul_smul ..) (fun _ _ => smul_inv_smul ..) ?_
    intro z hz
    rw [Polynomial.map_sub, map_X, map_C]
    rfl
  ext n
  rw [coeff_map, hasseDeriv_coeff, map_mul, map_natCast, ← coeff_map, hf]

variable (p : ℕ) [Fact p.Prime] [NormedField K] [NormedAlgebra ℚ_[p] K]
  [IsUltrametricDist K] [IsAlgClosed K] [MulSemiringAction G K]

/-- The divided derivative of the orbit polynomial has a root still close to `x`, and that
root has fewer conjugates. -/
private lemma descent (x : K) (hx : (orbit G x).Finite) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ g : G, ‖g • x - x‖ ≤ ε) {n m : ℕ} (hn : (orbit G x).ncard = n)
    (hm : 0 < m) (hmn : m < n) {c : ℝ} (hc : 0 ≤ c)
    (he : ‖(n.choose m : ℚ_[p])‖ * c ^ m = 1) :
    ∃ y : K, (orbit G y).Finite ∧ (orbit G y).ncard ≤ m ∧ ‖x - y‖ ≤ ε * c := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ_[p] K).injective
  let f := ∏ z ∈ hx.toFinset, (X - C z)
  have hcard : hx.toFinset.card = n := by rw [← Set.ncard_coe_finset, hx.coe_toFinset, hn]
  have hf : f.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hfd : f.natDegree = n := by
    unfold f
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [hcard]
  let P := hasseDeriv (n - m) f
  have hd : P.natDegree = m := by rw [natDegree_hasseDeriv, hfd]; omega
  have hl : ‖P.leadingCoeff‖ = ‖(n.choose m : ℚ_[p])‖ := by
    rw [leadingCoeff, hd, hasseDeriv_coeff, Nat.add_sub_of_le hmn.le, Nat.choose_symm hmn.le,
      show f.coeff n = 1 from hfd ▸ hf.coeff_natDegree, mul_one]
    simpa only [map_natCast] using norm_algebraMap' K (n.choose m : ℚ_[p])
  have hP : 0 < P.natDegree := hd.symm ▸ hm
  have heval : ‖P.eval x‖ ≤ ‖P.leadingCoeff‖ * (ε * c) ^ P.natDegree := by
    rw [hd, hl, mul_pow, mul_left_comm, he, mul_one]
    refine le_of_mul_le_mul_right ?_ (pow_pos hε (n - m))
    rw [← taylor_coeff, ← pow_add, Nat.add_sub_of_le hmn.le]
    simpa only [hcard] using norm_taylor_prod hε.le hx.toFinset (x := x) (by
      intro z hz
      obtain ⟨g, rfl⟩ := hx.mem_toFinset.mp hz
      rw [norm_sub_rev]; exact h g) (n - m)
  obtain ⟨y, hy, hxy⟩ := exists_root_norm_sub_le (IsAlgClosed.splits P) hP (by positivity) heval
  have hsmall := orbit_root_small (ne_zero_of_natDegree_gt hP) (orbit_hasse_fixed hx (n - m)) hy
  exact ⟨y, hsmall.1, hsmall.2.trans hd.le, hxy⟩

end Descent

private lemma tri {K : Type*} [NormedField K] [IsUltrametricDist K] {x y z : K} {δ : ℝ}
    (h : ‖x - y‖ ≤ δ) (h' : ‖y - z‖ ≤ δ) : ‖x - z‖ ≤ δ := by
  rw [← sub_add_sub_cancel x y z]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')

private lemma tri_action {K G : Type*} [NormedField K] [IsUltrametricDist K] [SMul G K]
    [IsIsometricSMul G K] {x y : K} {g : G} {δ : ℝ}
    (h : ‖g • x - x‖ ≤ δ) (hxy : ‖x - y‖ ≤ δ) : ‖g • y - y‖ ≤ δ := by
  refine tri ?_ (tri h hxy)
  rwa [← dist_eq_norm, (isometry_smul K g).dist_eq, dist_comm, dist_eq_norm]

section Ax

variable (p : ℕ) [Fact p.Prime] {K G : Type*}
  [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [IsAlgClosed K]
  [Group G] [MulSemiringAction G K] [IsIsometricSMul G K]

private lemma ax_aux (x : K) (hx : (orbit G x).Finite) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ g : G, ‖g • x - x‖ ≤ ε) :
    ∃ z : K, (∀ g : G, g • z = z) ∧ ‖x - z‖ ≤ ε * budget p (orbit G x).ncard := by
  induction hn : (orbit G x).ncard using Nat.strong_induction_on generalizing x ε with
  | h n ih =>
    rcases le_or_gt n 1 with hsmall | hlarge
    · have : Finite (orbit G x) := hx
      have hs := Set.ncard_le_one_iff_subsingleton.mp (hn.le.trans hsmall)
      refine ⟨x, fun g => hs ⟨g, rfl⟩ (mem_orbit_self x), ?_⟩
      rw [sub_self, norm_zero]
      exact mul_nonneg hε.le (zero_le_one.trans (one_le_budget ..))
    obtain ⟨m, c, hm, hmn, hc, he, hb⟩ := exists_step p hlarge
    obtain ⟨y, hy, hym, hxy⟩ := descent p x hx hε h hn hm hmn (zero_le_one.trans hc) he
    have hεc : ε ≤ ε * c := le_mul_of_one_le_right hε.le hc
    obtain ⟨z, hz, hyz⟩ := ih _ (hym.trans_lt hmn) y hy (hε.trans_le hεc)
      (fun g => tri_action ((h g).trans hεc) hxy) rfl
    refine ⟨z, hz, ?_⟩
    calc
      ‖x - z‖ ≤ ε * c * budget p (orbit G y).ncard :=
        tri (hxy.trans (le_mul_of_one_le_right (hε.le.trans hεc) (one_le_budget ..))) hyz
      _ ≤ ε * c * budget p m :=
        mul_le_mul_of_nonneg_left (budget_mono p hym) (hε.le.trans hεc)
      _ ≤ ε * budget p n := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hε.le

/-- Ax's approximation theorem, finite orbit version. -/
public theorem ax (x : K) (hx : (orbit G x).Finite) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ g : G, ‖g • x - x‖ ≤ ε) :
    ∃ y : K, (∀ g : G, g • y = y) ∧ ‖x - y‖ ≤ ε * (p : ℝ) ^ (p / (p - 1 : ℝ)^2) := by
  obtain ⟨y, hy, hxy⟩ := ax_aux p x hx hε h
  exact ⟨y, hy, hxy.trans (mul_le_mul_of_nonneg_left (budget_le ..) hε.le)⟩

public lemma one_le_ax_factor : 1 ≤ (p : ℝ) ^ (p / (p - 1 : ℝ)^2) :=
  (one_le_budget p 1).trans (budget_le ..)

public lemma ax_of_denseRange {C : Type*} [NormedField C] [IsUltrametricDist C]
    [SMul G C] [IsIsometricSMul G C]
    (hK : ∀ x : K, (orbit G x).Finite)
    (f : K → C) (hf : Isometry f) (he : ∀ g : G, ∀ y : K, f (g • y) = g • f y)
    (hd : DenseRange f)
    (x : C) {ε : ℝ} (hε : 0 < ε) (h : ∀ g : G, ‖g • x - x‖ ≤ ε) :
    ∃ y : K, (∀ g : G, g • y = y) ∧ ‖x - f y‖ ≤ ε * (p : ℝ) ^ (p / (p - 1 : ℝ)^2) := by
  obtain ⟨w, hw⟩ := hd.exists_dist_lt x hε
  rw [dist_eq_norm] at hw
  obtain ⟨y, hy, hwy⟩ := ax p w (hK w) hε fun g => by
    rw [← dist_eq_norm, ← hf.dist_eq, dist_eq_norm, he]
    exact tri_action (h g) hw.le
  refine ⟨y, hy, tri (hw.le.trans (le_mul_of_one_le_right hε.le (one_le_ax_factor p))) ?_⟩
  rwa [← dist_eq_norm, hf.dist_eq, dist_eq_norm]

end Ax

section Invariants
open IntermediateField

variable {p : ℕ} [Fact p.Prime]

public lemma finite_orbit_gal {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx : IsAlgebraic K x) : (orbit Gal(L/K) x).Finite := by
  obtain ⟨P, hP, hPx⟩ := hx
  refine (P.rootSet_finite L).subset ?_
  rintro _ ⟨g, rfl⟩
  exact mem_rootSet.mpr ⟨hP, show aeval (g x) P = 0 by rw [aeval_algHom_apply, hPx, map_zero]⟩

public theorem ax_cp (H : Subgroup (GQp p)) (x : ℂ_[p]) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ g ∈ H, ‖g • x - x‖ ≤ ε) :
    ∃ y : Qpbar p, (∀ g ∈ H, g y = y) ∧
      ‖x - y‖ ≤ ε * (p : ℝ) ^ (p / (p - 1 : ℝ)^2) := by
  have hd (w : Qpbar p) : (orbit H w).Finite :=
    (finite_orbit_gal (Algebra.IsAlgebraic.isAlgebraic w)).subset (orbit_subgroup_subset H w)
  obtain ⟨y, hy, hxy⟩ := ax_of_denseRange p hd (algebraMap (Qpbar p) ℂ_[p])
    (AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' _))
    (fun g => algebraMap_gqp_apply g.val)
    UniformSpace.Completion.denseRange_coe x hε (fun g => h g.val g.prop)
  exact ⟨y, fun g hg => hy ⟨g, hg⟩, hxy⟩

variable (K : IntermediateField ℚ_[p] (Qpbar p))

public theorem mem_completed_iff_fixed (x : ℂ_[p]) :
    x ∈ completed K ↔ ∀ g ∈ K.fixingSubgroup, g • x = x := by
  change x ∈ (completed K : Set ℂ_[p]) ↔ _
  rw [coe_completed]
  constructor
  · intro hx g hg
    refine closure_minimal ?_ (isClosed_eq (continuous_const_smul g) continuous_id) hx
    rintro _ ⟨y, rfl⟩
    change g • algebraMap (Qpbar p) ℂ_[p] y = algebraMap (Qpbar p) ℂ_[p] y
    rw [← algebraMap_gqp_apply, (K.mem_fixingSubgroup_iff g).mp hg _ y.prop]
  · intro h
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    let c := (p : ℝ) ^ (p / (p - 1 : ℝ)^2)
    have hc : 0 < c := zero_lt_one.trans_le (one_le_ax_factor p)
    have hδ : 0 < ε / 2 / c := by positivity
    obtain ⟨y, hy, hxy⟩ := ax_cp K.fixingSubgroup x hδ (fun g hg => by
      rw [h g hg, sub_self, norm_zero]
      exact hδ.le)
    have hym : y ∈ K := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup K]
      exact (mem_fixedField_iff ..).mpr hy
    refine ⟨(y : ℂ_[p]), ⟨⟨y, hym⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact hxy.trans_lt ((div_mul_cancel₀ _ hc.ne').trans_lt (half_lt_self hε))

public theorem mem_of_fixed [FiniteDimensional ℚ_[p] K] (x : ℂ_[p])
    (h : ∀ g ∈ K.fixingSubgroup, g • x = x) :
    ∃ y : K, algebraMap K ℂ_[p] y = x := by
  have hiso : Isometry (algebraMap K ℂ_[p]) :=
    AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' _)
  change x ∈ Set.range _
  rw [← hiso.isClosedEmbedding.isClosed_range.closure_eq, ← coe_completed]
  exact (mem_completed_iff_fixed ..).mpr h

public theorem mem_qp_of_fixed (x : ℂ_[p]) (h : ∀ g : GQp p, g • x = x) :
    ∃ y : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] y = x := by
  obtain ⟨y, hy⟩ := mem_of_fixed ⊥ x (fun g _ => h g)
  obtain ⟨z, hz⟩ := (show ∃ z, algebraMap ℚ_[p] (Qpbar p) z = y from y.prop)
  refine ⟨z, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qpbar p) ℂ_[p], hz]
  exact hy

end Invariants

end OAI.NumberTheory.Transcendence.Arith.Local
