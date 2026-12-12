module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Count.Defs
import OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Height
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Counting: basic setup

Bookkeeping for the free coefficients of a family, elementary
algebraic facts used with the Galois condition, and a reduction
of the count conclusion to the purely archimedean setting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Count

open Filter Polynomial

namespace Family

variable (F : Family)

lemma c_zero (h : F.monic = false) : F.c = 0 :=
  not_ne_iff.mp fun hc ↦ Bool.false_ne_true (h.symm.trans (F.fixed hc).1)

lemma lo_le_hi : F.lo ≤ F.hi := by
  unfold lo hi
  split
  · omega
  next h =>
    have := F.fixed h
    split <;> omega

lemma hi_le : F.hi ≤ F.d := by unfold hi; split <;> omega

lemma hi_ge : F.d ≤ F.hi + 1 := by unfold hi; split <;> omega

lemma npos : 0 < F.n := by
  have := F.lo_le_hi
  unfold n; omega

lemma n_le : F.n ≤ F.d + 1 :=
  (Nat.sub_le ..).trans (Nat.add_le_add_right F.hi_le 1)

lemma n_primitive (h : F.monic = false) : F.n = F.d + 1 := by
  simp [n, lo, hi, h, F.c_zero h]

lemma n_monicFree (h : F.monic = true) (hc : F.c = 0) : F.n = F.d := by
  simp [n, lo, hi, h, hc, Nat.sub_add_cancel F.dpos]

lemma n_prescribed (h : F.c ≠ 0) : F.n = F.d - 1 := by
  simp [n, lo, hi, h, (F.fixed h).1]

lemma slot_injective : Function.Injective F.slot :=
  fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)

lemma slot_bounds (i : Fin F.n) : F.lo ≤ F.slot i ∧ F.slot i ≤ F.hi := by
  have h := i.isLt
  unfold n at h
  unfold slot
  omega

lemma exists_slot {j : ℕ} (hl : F.lo ≤ j) (hh : j ≤ F.hi) : ∃ i, F.slot i = j :=
  ⟨⟨j - F.lo, by unfold n; omega⟩, Nat.add_sub_of_le hl⟩

lemma slot_lt (h : F.monic = true) (i : Fin F.n) : F.slot i < F.d :=
  (F.slot_bounds i).2.trans_lt (by simp [hi, h, Nat.sub_lt F.dpos])

lemma slot_pos (h : F.c ≠ 0) (i : Fin F.n) : 0 < F.slot i :=
  lt_of_lt_of_le (by simp [lo, h]) (F.slot_bounds i).1

section

variable {R S : Type} [CommRing R] [CommRing S] (x : Fin F.n → R)

def free : R[X] →ₗ[R] (Fin F.n → R) :=
  LinearMap.pi fun i ↦ lcoeff R (F.slot i)

lemma free_apply (f : R[X]) (i : Fin F.n) : F.free f i = f.coeff (F.slot i) := rfl

lemma Q_apply : F.Q x = ∑ i, monomial (F.slot i) (x i) := by
  simp [Q, LinearMap.sum_apply]

lemma coeff_Q (i : Fin F.n) : (F.Q x).coeff (F.slot i) = x i := by
  simp [Q_apply, finsetSum_coeff, coeff_monomial, F.slot_injective.eq_iff]

lemma coeff_Q_zero {j : ℕ} (h : ∀ i, F.slot i ≠ j) : (F.Q x).coeff j = 0 := by
  simp [Q_apply, finsetSum_coeff, coeff_monomial, h]

lemma natDegree_Q : (F.Q x).natDegree ≤ F.hi :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ h ↦ F.coeff_Q_zero x
    (fun i ↦ ((F.slot_bounds i).2.trans_lt h).ne)

lemma base_zero (h : F.monic = false) : (F.base : R[X]) = 0 := by
  simp [base, h, F.c_zero h]

lemma poly_eq_Q (h : F.monic = false) : F.poly x = F.Q x := by
  rw [poly, F.base_zero h, zero_add]

lemma coeff_base (i : Fin F.n) : (F.base : R[X]).coeff (F.slot i) = 0 := by
  cases h : F.monic with
  | false => simp [F.base_zero h]
  | true =>
    by_cases hc : F.c = 0
    · simp [base, h, hc, coeff_X_pow, (F.slot_lt h i).ne]
    · rw [base, ite_eq_left h, coeff_add, coeff_X_pow, ite_eq_right (F.slot_lt h i).ne,
        coeff_C, ite_eq_right (F.slot_pos hc i).ne', zero_add]

lemma coeff_poly (i : Fin F.n) : (F.poly x).coeff (F.slot i) = x i := by
  rw [poly, coeff_add, coeff_base, coeff_Q, zero_add]

@[simp] lemma free_Q : F.free (F.Q x) = x := funext (F.coeff_Q x)

@[simp] lemma free_base : F.free (F.base : R[X]) = 0 := funext F.coeff_base

@[simp] lemma free_poly : F.free (F.poly x) = x := funext (F.coeff_poly x)

lemma Q_injective : Function.Injective (F.Q (R := R)) :=
  Function.LeftInverse.injective (g := F.free) F.free_Q

lemma poly_injective : Function.Injective (F.poly (R := R)) :=
  Function.LeftInverse.injective (g := F.free) F.free_poly

lemma Q_single (i : Fin F.n) (z : R) :
    F.Q (Pi.single i z) = monomial (F.slot i) z := by
  simp [F.Q_apply, Pi.single_apply, apply_ite]

variable (g : R →+* S)

lemma map_base : F.base.map g = F.base := by
  cases h : F.monic <;> simp [base, h]

lemma map_Q : (F.Q x).map g = F.Q (fun i ↦ g (x i)) := by
  simp [F.Q_apply, Polynomial.map_sum]

lemma map_poly : (F.poly x).map g = F.poly (fun i ↦ g (x i)) := by
  rw [poly, Polynomial.map_add, F.map_base, F.map_Q]
  rfl

/-- Constraints from the fixed coefficients, scaled by s. -/
structure Shape (s : R) (f : R[X]) : Prop where
  degree : f.natDegree ≤ F.d
  top : F.monic = true → f.coeff F.d = s
  bot : F.c ≠ 0 → f.coeff 0 = s * F.c

lemma shape_base : F.Shape 1 (F.base : R[X]) where
  degree := (natDegree_add_le ..).trans (max_le (by
    split
    · exact natDegree_X_pow_le _
    · simp) (by simp))
  top h := by rw [base, ite_eq_left h, coeff_add, coeff_X_pow_self, coeff_C, ite_eq_right F.dpos.ne', add_zero]
  bot hc := by simp [base, (F.fixed hc).1, F.dpos.ne]

lemma shape_Q : F.Shape 0 (F.Q x) :=
  ⟨(F.natDegree_Q x).trans F.hi_le,
    fun h ↦ F.coeff_Q_zero x fun i ↦ (F.slot_lt h i).ne,
    fun hc ↦ (F.coeff_Q_zero x fun i ↦ (F.slot_pos hc i).ne').trans (zero_mul _).symm⟩

variable {F} {s t : R} {f f' : R[X]}

lemma Shape.add (h : F.Shape s f) (h' : F.Shape t f') : F.Shape (s+t) (f+f') where
  degree := (natDegree_add_le ..).trans (max_le h.degree h'.degree)
  top m := by rw [coeff_add, h.top m, h'.top m]
  bot c := by rw [coeff_add, h.bot c, h'.bot c, add_mul]

lemma Shape.smul (h : F.Shape s f) (u : R) : F.Shape (u*s) (u • f) where
  degree := (natDegree_smul_le ..).trans h.degree
  top m := by rw [coeff_smul, h.top m, smul_eq_mul]
  bot c := by rw [coeff_smul, h.bot c, smul_eq_mul, mul_assoc]

lemma Shape.map (h : F.Shape s f) (g : R →+* S) : F.Shape (g s) (f.map g) where
  degree := natDegree_map_le.trans h.degree
  top m := by rw [coeff_map, h.top m]
  bot c := by rw [coeff_map, h.bot c, map_mul, map_intCast]

variable (F)

lemma shape_at (s : R) : F.Shape s (s • F.base + F.Q x) := by
  simpa using (F.shape_base.smul s).add (F.shape_Q x)

lemma shape_poly : F.Shape 1 (F.poly x) := by
  simpa [poly] using F.shape_at x 1

variable {F}

lemma Shape.unique (h : F.Shape s f) (h' : F.Shape s f') (he : F.free f = F.free f') :
    f = f' := by
  ext j
  rcases lt_or_ge j F.lo with hl | hl
  · unfold lo at hl
    split at hl
    · omega
    next hc =>
      rw [show j = 0 by omega, h.bot hc, h'.bot hc]
  rcases le_or_gt j F.hi with hh | hh
  · obtain ⟨i,rfl⟩ := F.exists_slot hl hh
    exact congrFun he i
  rcases le_or_gt j F.d with hd | hd
  · unfold hi at hh
    split at hh
    next hm =>
      rw [show j = F.d by omega, h.top hm, h'.top hm]
    · omega
  · rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hd),
      coeff_eq_zero_of_natDegree_lt (h'.degree.trans_lt hd)]

lemma Shape.base_add (h : F.Shape s f) :
    s • F.base + F.Q (F.free f) = f :=
  (F.shape_at _ _).unique h (by simp)

lemma Shape.Q_free (h : F.Shape 0 f) : F.Q (F.free f) = f := by
  simpa using h.base_add

lemma Shape.poly_free (h : F.Shape 1 f) : F.poly (F.free f) = f := by
  simpa [poly] using h.base_add

lemma Shape.degree_zeroCase (h : F.Shape 0 f) : f.natDegree ≤ F.hi := by
  rw [← h.Q_free]
  exact F.natDegree_Q _

end

lemma norm_free_le {R : Type} [NormedCommRing R] (f : R[X]) :
    ‖F.free f‖ ≤ f.supNorm :=
  (pi_norm_le_iff_of_nonneg f.supNorm_nonneg).mpr fun _ ↦ f.le_supNorm _

@[simp] lemma supNorm_Q {R : Type} [NormedCommRing R] (x : Fin F.n → R) :
    (F.Q x).supNorm = ‖x‖ := by
  refine le_antisymm (Approx.supNorm_le_iff.mpr fun j ↦ ?_) ?_
  · by_cases h : ∃ i, F.slot i = j
    · obtain ⟨i,rfl⟩ := h
      rw [coeff_Q]
      exact norm_le_pi_norm _ _
    · rw [F.coeff_Q_zero x (not_exists.mp h), norm_zero]
      exact norm_nonneg _
  · simpa using F.norm_free_le (F.Q x)

variable {F} {f : ℤ[X]}

lemma Member.ne (h : F.Member f) : f ≠ 0 :=
  leadingCoeff_ne_zero.mp h.lc.ne'

lemma Member.pos (h : F.Member f) : 0 < f.coeff F.d := by
  rw [← h.degree]; exact h.lc

lemma Member.shape (h : F.Member f) : F.Shape 1 f where
  degree := h.degree.le
  top hm := by rw [← h.degree]; exact h.monic hm
  bot hc := by simp [h.coeff hc]

lemma Shape.member (h : F.Shape 1 f) (hp : 0 < f.coeff F.d) : F.Member f := by
  have hd := natDegree_eq_of_le_of_coeff_ne_zero h.degree hp.ne'
  exact ⟨hd, by rwa [leadingCoeff, hd], fun hm ↦ by rw [Monic, leadingCoeff, hd]; exact h.top hm,
    fun hc ↦ by simpa using h.bot hc⟩

lemma Member.mem_family (h : F.Member f) (hm : F.monic = true) : f ∈ F.family :=
  ⟨h, (h.monic hm).isPrimitive⟩

end Family

/-! ## Truncated root distances -/

section

variable {K : Type} [NormedField K] {f : ℤ[X]} {ξ : K}

lemma D_least (f : ℤ[X]) (ξ : K) :
    IsLeast (insert 1 {z | ∃ x : K, aeval x f = 0 ∧ z = dist ξ x}) (D f ξ) := by
  unfold D
  let g := f.map (algebraMap ℤ K)
  by_cases hg : g = 0
  · have h : IsLeast (insert 1 {z | ∃ x : K, aeval x f = 0 ∧ z = dist ξ x}) 0 := by
      constructor
      · right
        exact ⟨ξ, by unfold g at hg; rw [aeval_def, ← eval_map, hg, eval_zero], (dist_self _).symm⟩
      · rintro _ (rfl | ⟨x,_,rfl⟩)
        · exact zero_le_one
        · exact dist_nonneg
    rwa [h.csInf_eq]
  · have hf : {z | ∃ x : K, aeval x f = 0 ∧ z = dist ξ x}.Finite := by
      classical
      refine (g.roots.toFinset.finite_toSet.image (dist ξ)).subset ?_
      rintro _ ⟨x,hx,rfl⟩
      refine ⟨x, Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hg).mpr ?_)), rfl⟩
      rw [aeval_def, ← eval_map] at hx
      exact hx
    obtain ⟨x,hx,hl⟩ := Set.exists_min_image _ id (hf.insert 1) (Set.insert_nonempty ..)
    rw [(IsLeast.csInf_eq ⟨hx,hl⟩)]
    exact ⟨hx,hl⟩

lemma D_le_one : D f ξ ≤ 1 := (D_least f ξ).2 (Or.inl rfl)

lemma D_nonneg : 0 ≤ D f ξ := by
  rcases (D_least f ξ).1 with h | ⟨_,_,h⟩
  · exact h.ge.trans' zero_le_one
  · exact h.ge.trans' dist_nonneg

lemma D_le_dist {x : K} (h : aeval x f = 0) : D f ξ ≤ dist ξ x :=
  (D_least f ξ).2 (Or.inr ⟨x,h,rfl⟩)

lemma D_le_iff {r : ℝ} (hr : r < 1) :
    D f ξ ≤ r ↔ ∃ x : K, aeval x f = 0 ∧ dist ξ x ≤ r := by
  refine ⟨fun h ↦ ?_, fun ⟨_,h,h'⟩ ↦ (D_le_dist h).trans h'⟩
  rcases (D_least f ξ).1 with h' | ⟨x,hx,h'⟩
  · exact ((h.trans_lt hr).ne h').elim
  · exact ⟨x,hx,h'.ge.trans h⟩

lemma D_eq_of_roots {g : ℤ[X]} (h : ∀ x : K, aeval x f = 0 ↔ aeval x g = 0) :
    D f ξ = D g ξ := by
  simp only [D, h]

end

/-! ## Galois group -/

theorem irreducible_of_transitive {K L : Type} [Field K] [Field L] [Algebra K L] {f : K[X]}
    (hd : 0 < f.natDegree)
    (hc : (f.rootSet L).ncard = f.natDegree)
    (htrans : ∀ x ∈ f.rootSet L, ∀ y ∈ f.rootSet L, ∃ σ : L ≃ₐ[K] L, σ x = y) :
    Irreducible f := by
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨x,hx⟩ := (Set.ncard_pos (f.rootSet L).toFinite).mp (hc.symm ▸ hd)
  have he := (mem_rootSet_of_ne hf).mp hx
  have hx' := (show IsAlgebraic K x from ⟨f,hf,he⟩).isIntegral
  have hs : f.rootSet L ⊆ (minpoly K x).rootSet L := by
    intro y hy
    obtain ⟨σ,rfl⟩ := htrans x hx y hy
    rw [mem_rootSet_of_ne (minpoly.ne_zero hx'), aeval_algHom_apply, minpoly.aeval, map_zero]
  have hle : f.natDegree ≤ (minpoly K x).natDegree :=
    hc.ge.trans ((Set.ncard_le_ncard hs).trans (ncard_rootSet_le ..))
  exact (associated_of_dvd_of_natDegree_le (minpoly.dvd K x he) hf hle).irreducible
    (minpoly.irreducible hx')

theorem HasFullGaloisGroup.irreducible {K : Type} [Field K] {f : K[X]}
    (h : HasFullGaloisGroup f) (hd : 0 < f.natDegree) : Irreducible f := by
  classical
  refine irreducible_of_transitive hd h.1 ?_
  intro x hx y hy
  obtain ⟨σ,hσ⟩ := h.2 (Equiv.swap ⟨x,hx⟩ ⟨y,hy⟩)
  exact ⟨σ, by simpa using hσ ⟨x,hx⟩⟩

theorem HasFullGaloisGroup.separable {K : Type} [Field K] {f : K[X]}
    (h : HasFullGaloisGroup f) (hf : f ≠ 0) : f.Separable :=
  (card_rootSet_eq_natDegree_iff_of_splits hf (SplittingField.splits f)).mp (by
    rw [Set.fintypeCard_eq_ncard]; exact h.1)

theorem symmetric.irreducible_map {f : ℤ[X]} (h : symmetric f) (hd : 0 < f.natDegree) :
    Irreducible (f.map (algebraMap ℤ ℚ)) :=
  HasFullGaloisGroup.irreducible h (by rwa [Approx.natDegree_map_int])

theorem symmetric.irreducible {f : ℤ[X]} (h : symmetric f) (hd : 0 < f.natDegree)
    (hp : f.IsPrimitive) : Irreducible f :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mpr (h.irreducible_map hd)

theorem symmetric.separable_map {K : Type} [Field K] [CharZero K] {f : ℤ[X]}
    (h : symmetric f) (hf : f ≠ 0) : (f.map (algebraMap ℤ K)).Separable := by
  have hs := HasFullGaloisGroup.separable h (Approx.map_int_ne_zero hf)
  rw [IsScalarTower.algebraMap_eq ℤ ℚ K, ← Polynomial.map_map]
  exact hs.map

theorem symmetric.ncard_rootSet_iff {K : Type} [Field K] [CharZero K] {f : ℤ[X]}
    (h : symmetric f) (hf : f ≠ 0) :
    (f.rootSet K).ncard = f.natDegree ↔ (f.map (algebraMap ℤ K)).Splits := by
  classical
  rw [rootSet_def, aroots_def, Set.ncard_coe_finset, splits_iff_card_roots,
    Approx.natDegree_map_int, Multiset.toFinset_card_of_nodup]
  exact nodup_roots (h.separable_map hf)

/-! ## Purely archimedean targets -/

theorem System.finite_counted {S : Finset Nat.Primes} (T : System S) (F : Family)
    (t : T.Rate) (gal : Bool) (H : ℝ) :
    (T.counted F t gal H).Finite :=
  (Approx.finite_supNorm_le F.d H).subset fun _ hf ↦ ⟨hf.1.1.degree.le,hf.2.1⟩

namespace Targets

variable (T : Targets ℝ) (F : Family) (t : Fin T.k → ℝ)

def sys : System ∅ := ⟨T, fun p ↦ isEmptyElim p⟩

def rate : T.sys.Rate := Sum.elim t (fun i ↦ isEmptyElim i.1)

def charts (c : Chart F T) : Charts F T.sys := ⟨c, fun p ↦ isEmptyElim p⟩

lemma inFields {E : IntermediateField ℚ ℝ} (h : ∀ i, T.ξ i ∈ E) :
    T.sys.InFields E (fun _ ↦ ⊥) :=
  ⟨h, fun p ↦ isEmptyElim p⟩

lemma independent (hk : T.k < F.n) (h : AlgebraicIndependent ℚ T.ξ) :
    T.sys.Independent F :=
  ⟨⟨hk, fun p ↦ isEmptyElim p⟩, h, fun p ↦ isEmptyElim p, fun p ↦ isEmptyElim p⟩

lemma rate_pos (h : ∀ i, 0 < t i) (i) : 0 < T.rate t i := by
  cases i with
  | inl i => exact h _
  | inr j => exact isEmptyElim j.1

lemma b : T.sys.b (T.rate t) = ∑ i, t i := by
  rw [System.b, Fintype.sum_sum_type, add_comm, Fintype.sum_empty, zero_add]
  rfl

lemma M (H : ℝ) :
    T.sys.M F (T.rate t) H = H ^ ((F.n:ℝ) - ∑ i, t i) := by
  rw [System.M, Fintype.prod_empty, mul_one]
  rfl

lemma density_monic (c : Chart F T) (hm : F.monic = true) :
    (T.charts F c).density = c.realDensity := by
  rw [Charts.density, Fintype.prod_empty, eulerFactor, ite_eq_left hm, mul_one, mul_one]
  rfl

lemma prod_distance (f : ℤ[X]) :
    (∏ i, T.sys.distance f i) = ∏ i, D f (T.ξ i) := by
  rw [Fintype.prod_sum_type, mul_comm, Fintype.prod_empty, one_mul]
  rfl

lemma close (H : ℝ) (f : ℤ[X]) :
    T.sys.close (T.rate t) H f ↔ ∀ i, D f (T.ξ i) ≤ H ^ (-t i) := by
  refine ⟨fun h i ↦ h (.inl i), fun h i ↦ ?_⟩
  cases i with
  | inl i => exact h _
  | inr j => exact isEmptyElim j.1

end Targets

/-! ## Existence consequence -/

lemma radius_pos (p : Nat.Primes) (t H : ℝ) : 0 < radius p t H :=
  zpow_pos (Nat.cast_pos.mpr p.property.pos) _

namespace System

variable {S : Finset Nat.Primes}

lemma M_pos (T : System S) (F : Family) (t : T.Rate) {H : ℝ} (hH : 0 < H) :
    0 < T.M F t H :=
  mul_pos (Real.rpow_pos_of_pos hH _) (Finset.prod_pos fun _ _ ↦
    Finset.prod_pos fun _ _ ↦ radius_pos ..)

lemma Conclusion.exists_counted {T : System S} {F : Family} (h : T.Conclusion F)
    (t : T.Rate) (ht : ∀ i, 0 < t i) (hb : T.b t < F.n) (gal : Bool) :
    ∀ᶠ H in atTop, (T.counted F t gal H).Nonempty := by
  obtain ⟨c⟩ := h.charts
  obtain ⟨δ,hδ,ha⟩ := h.asymptotic t ht hb c
  have hz := (tendsto_rpow_neg_atTop hδ).eventually (gt_mem_nhds (h.positive c))
  filter_upwards [eventually_gt_atTop (0:ℝ), ha, hz] with H hH hA hZ
  have hr : H ^ (-δ) * T.M F t H < c.density * T.M F t H :=
    mul_lt_mul_of_pos_right hZ (T.M_pos F t hH)
  rw [← Set.ncard_pos (h.finite ..), ← Nat.cast_pos (α := ℝ)]
  linarith [(abs_le.mp (hA gal)).1]

end System

/-! ## Radius and scale -/

section

variable (p : Nat.Primes) (t : ℝ) {H : ℝ}

lemma radius_bounds (hH : 0 < H) :
    radius p t H ≤ H ^ (-t) ∧ H ^ (-t) < p.val * radius p t H := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hp' := zero_lt_one.trans hp
  have he : H ^ (-t) = (p.val : ℝ) ^ (-(t * Real.logb p.val H)) := by
    rw [mul_comm t, ← mul_neg, Real.rpow_mul hp'.le, Real.rpow_logb hp' hp.ne' hH]
  rw [he, radius, ← Real.rpow_intCast, Int.cast_neg]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg (Int.le_ceil _))
  · nth_rw 3 [← Real.rpow_one (p.val : ℝ)]
    rw [← Real.rpow_add hp']
    exact Real.rpow_lt_rpow_of_exponent_lt hp (by
      dsimp [ell]; linarith [Int.ceil_lt_add_one (t * Real.logb p.val H)])

/-- p^ell, as an element of the local field. -/
def shrink (H : ℝ) : Local p := (p.val : Local p) ^ ell p t H

lemma norm_shrink (H : ℝ) : ‖shrink p t H‖ = radius p t H := by
  rw [shrink, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg]; rfl

lemma shrink_ne (H : ℝ) : shrink p t H ≠ 0 := by
  rw [← norm_pos_iff, norm_shrink]
  exact radius_pos ..

lemma norm_le_of_lt_p_mul {q : ℕ} [hq : Fact q.Prime] {x y : ℚ_[q]}
    (h : ‖x‖ < q * ‖y‖) : ‖x‖ ≤ ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by rintro rfl; simp at h; exact h.not_ge (norm_nonneg _)
  have hp : (1 : ℝ) < q := by exact_mod_cast hq.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy] at h ⊢
  have he : (q : ℝ) * (q : ℝ) ^ (-y.valuation) = (q : ℝ) ^ (1 + -y.valuation) := by
    rw [zpow_add₀ (zero_lt_one.trans hp).ne', zpow_one]
  rw [he, zpow_lt_zpow_iff_right₀ hp] at h
  rw [zpow_le_zpow_iff_right₀ hp]
  omega

lemma norm_le_radius (hH : 0 < H) (x : Local p) :
    ‖x‖ ≤ radius p t H ↔ ‖x‖ ≤ H ^ (-t) := by
  obtain ⟨l,u⟩ := radius_bounds p t hH
  refine ⟨fun h ↦ h.trans l, fun h ↦ ?_⟩
  rw [← norm_shrink] at u ⊢
  exact norm_le_of_lt_p_mul (h.trans_lt u)

end

namespace System

variable {S : Finset Nat.Primes} (T : System S) (F : Family) (t : T.Rate)

def rounding : ℝ := ∏ p : S, ∏ _ : Fin (T.finite p).k, (p.val.val : ℝ)

lemma rounding_pos : 0 < T.rounding :=
  Finset.prod_pos fun p _ ↦ Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr p.val.property.pos

lemma b_eq : T.b t = T.bArch t + ∑ p : S, ∑ i, t (.inr ⟨p,i⟩) := by
  rw [b, Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

lemma M_bounds {H : ℝ} (hH : 0 < H) :
    T.M F t H ≤ H ^ ((F.n : ℝ) - T.b t) ∧
    H ^ ((F.n : ℝ) - T.b t) ≤ T.rounding * T.M F t H := by
  have he : (F.n : ℝ) - T.b t = ((F.n : ℝ) - T.bArch t) +
      ∑ p : S, ∑ i, -(t (.inr ⟨p,i⟩)) := by
    simp only [b_eq, Finset.sum_neg_distrib]
    ring
  rw [M, he, Real.rpow_add hH]
  simp only [Real.rpow_sum_of_pos hH]
  constructor
  · exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (radius_pos ..).le)
      fun _ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ (radius_pos ..).le) fun _ _ ↦
        (radius_bounds _ _ hH).1) (Real.rpow_nonneg hH.le _)
  · rw [mul_left_comm T.rounding]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hH.le _)
    simp only [rounding, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg hH.le _)
      fun _ _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hH.le _) fun _ _ ↦
        (radius_bounds _ _ hH).2.le

lemma M_order :
    T.M F t =Θ[atTop] (fun H : ℝ ↦ H ^ ((F.n : ℝ) - T.b t)) := by
  constructor
  · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with H hH
    rw [Real.norm_of_nonneg (T.M_pos F t hH).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hH.le _), one_mul]
    exact (T.M_bounds F t hH).1
  · refine Asymptotics.isBigO_iff.mpr ⟨T.rounding, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with H hH
    rw [Real.norm_of_nonneg (T.M_pos F t hH).le, Real.norm_of_nonneg (Real.rpow_nonneg hH.le _)]
    exact (T.M_bounds F t hH).2

lemma distance_bounds (f : ℤ[X]) (i : T.Index) :
    0 ≤ T.distance f i ∧ T.distance f i ≤ 1 := by
  cases i <;> exact ⟨D_nonneg,D_le_one⟩

lemma prod_distance_le {H : ℝ} (hH : 0 < H) {f : ℤ[X]} (h : T.close t H f) :
    (∏ i, T.distance f i) ≤ H ^ (-T.b t) := by
  rw [b, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hH]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (T.distance_bounds ..).1) fun i _ ↦ h i

/-- Obstruction phrased at an external height bound. -/
def External : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
    ∀ f, F.Member f → f.supNorm ≤ H →
      H ^ (-(F.n : ℝ) - ε) < ∏ i, T.distance f i

variable {T F}

lemma External.none (h : T.External F) (hb : (F.n : ℝ) < T.b t) :
    ∀ᶠ H in atTop, ∀ f, F.Member f → f.supNorm ≤ H → ¬ T.close t H f := by
  filter_upwards [h _ (sub_pos.mpr hb), eventually_gt_atTop 0] with H hH hH' f hf hF hc
  have hlow := hH f hf hF
  rw [show -(F.n : ℝ) - (T.b t - F.n) = -T.b t by ring] at hlow
  exact hlow.not_ge (T.prod_distance_le t hH' hc)

lemma External.obstruction (h : T.External F) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ f, F.Member f →
      c * f.supNorm ^ (-(F.n : ℝ) - ε) ≤ ∏ i, T.distance f i := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((h ε hε).and (eventually_ge_atTop 1))
  have h1 := (hH H le_rfl).2
  have hp := zero_lt_one.trans_le h1
  refine ⟨H ^ (-(F.n : ℝ) - ε), Real.rpow_pos_of_pos hp _, fun f hf ↦ ?_⟩
  rw [← Real.mul_rpow hp.le f.supNorm_nonneg]
  exact ((hH _ (le_mul_of_one_le_right hp.le (Approx.one_le_supNorm hf.ne))).1 f hf
    (le_mul_of_one_le_left f.supNorm_nonneg h1)).le

end System

end OAI.NumberTheory.Transcendence.CurvePeriods.Count
