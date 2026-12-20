module

public import Mathlib.Data.Finite.Sum
public import Mathlib.RingTheory.MvPowerSeries.Rename

set_option backward.isDefEq.respectTransparency false

/-!
# Probe and packet variables

Iterated multivariate series are naturally series in all variables.
Our convention puts probe variables in the left summand (inner)
and packet variables in the right summand (outer).
-/

public section

noncomputable section

namespace MvPowerSeries

open Finsupp

variable {σ τ R : Type*} [CommRing R]

lemma _root_.Finsupp.sumElim_inj
    {M : Type*} [Zero M] {a a' : σ →₀ M} {b b' : τ →₀ M} :
    a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  change sumFinsuppEquivProdFinsupp.symm (a, b) =
    sumFinsuppEquivProdFinsupp.symm (a',  b') ↔ _
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

private def unpair (f : MvPowerSeries (σ ⊕ τ) R) :
    MvPowerSeries τ (MvPowerSeries σ R) :=
  fun b a => coeff (a.sumElim b) f

private lemma coeff_unpair (a : σ →₀ ℕ) (b : τ →₀ ℕ) (f : MvPowerSeries (σ ⊕ τ) R) :
    coeff a (coeff b (unpair f)) = coeff (a.sumElim b) f := rfl

private lemma unpair_C (r : R) :
    unpair (σ := σ) (τ := τ) (C r) = C (C r) := by
  classical
  ext b a
  rw [coeff_unpair, coeff_C, coeff_C]
  have h : a.sumElim b = 0 ↔ a = 0 ∧ b = 0 := by
    rw [← sumElim_zero_zero, sumElim_inj]
  by_cases hb : b = 0
  · subst b
    simp [h, coeff_C]
  simp [h, hb, coeff_zero]

private lemma unpair_mul (f g : MvPowerSeries (σ ⊕ τ) R) :
    unpair (f * g) = unpair f * unpair g := by
  classical
  ext b a
  rw [coeff_unpair, coeff_mul, coeff_mul, map_sum]
  rw [← image_sumElim_product_antidiagonal, Finset.sum_image, Finset.sum_product]
  · rw [Finset.sum_comm]
    simp only [coeff_mul, coeff_unpair]
  rintro ⟨⟨x, y⟩,z, w⟩ _ ⟨⟨x', y'⟩, z', w'⟩ _ h
  simp only [Prod.mk.injEq, sumElim_inj] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩

/-- Group variables as an iterated power series. -/
def curry (σ τ R : Type*) [CommRing R] :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries τ (MvPowerSeries σ R) where
  toFun := unpair
  invFun f d :=
    let ab := sumFinsuppEquivProdFinsupp d
    coeff ab.1 (coeff ab.2 f)
  left_inv f := by
    ext d
    change coeff _ (coeff _ (unpair f)) = _
    rw [coeff_unpair]
    congr 2
    exact sumFinsuppEquivProdFinsupp.symm_apply_apply d
  right_inv f := by
    ext b a
    rw [coeff_unpair]
    change coeff _ (coeff _ f) = _
    rw [show a.sumElim b = sumFinsuppEquivProdFinsupp.symm (a, b) from rfl,
      Equiv.apply_symm_apply]
  map_mul' := unpair_mul
  map_add' _ _ := by ext; simp only [map_add, coeff_unpair]
  commutes' r := by simp [algebraMap_apply, unpair_C]

lemma coeff_coeff_curry (a : σ →₀ ℕ) (b : τ →₀ ℕ) (f : MvPowerSeries (σ ⊕ τ) R) :
    coeff a (coeff b (curry σ τ R f)) = coeff (a.sumElim b) f := coeff_unpair a b f

lemma coeff_curry_symm (a : σ →₀ ℕ) (b : τ →₀ ℕ)
    (f : MvPowerSeries τ (MvPowerSeries σ R)) :
    coeff (a.sumElim b) ((curry σ τ R).symm f) = coeff a (coeff b f) := by
  rw [← coeff_coeff_curry, AlgEquiv.apply_symm_apply]

@[simp] lemma curry_C (r : R) :
    curry σ τ R (C r) = C (C r) := unpair_C r

lemma curry_monomial (a : σ →₀ ℕ) (b : τ →₀ ℕ) (r : R) :
    curry σ τ R (monomial (a.sumElim b) r) = monomial b (monomial a r) := by
  classical
  ext y x
  rw [coeff_coeff_curry, coeff_monomial, coeff_monomial]
  simp only [sumElim_inj]
  by_cases hy : y = b
  · subst y; simp [coeff_monomial]
  simp [hy, coeff_zero]

@[simp] lemma curry_X_inl (i : σ) :
    curry σ τ R (X (.inl i)) = C (X i) := by
  simpa [X] using curry_monomial (single i 1) (0 : τ →₀ ℕ) (1 : R)

@[simp] lemma curry_X_inr (j : τ) :
    curry σ τ R (X (.inr j)) = X j := by
  simpa [X] using curry_monomial (0 : σ →₀ ℕ) (single j 1) (1 : R)

lemma exists_sum_X [Fintype σ] (f : MvPowerSeries σ R) :
    ∃ g : σ → MvPowerSeries σ R, f = C (constantCoeff f) + ∑ i, X i * g i := by
  classical
  let pick (d : σ →₀ ℕ) :=
    if h : d.support.Nonempty then some h.choose else none
  let g (i : σ) : MvPowerSeries σ R :=
    fun d => if pick (d + single i 1) = some i then coeff (d + single i 1) f else 0
  refine ⟨g, ?_⟩
  ext d
  by_cases hd : d = 0
  · subst d
    simp
  rw [map_add, coeff_C, if_neg hd, zero_add, map_sum]
  have h := d.support_nonempty_iff.mpr hd
  let i := h.choose
  have hi : single i 1 ≤ d :=
    single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp h.choose_spec))
  have hp : pick d = some i := dif_pos h
  rw [Finset.sum_eq_single i]
  · rw [X, coeff_monomial_mul, if_pos hi, one_mul]
    simp [g, coeff_apply, tsub_add_cancel_of_le hi, hp]
  · intro j _ hji
    rw [X, coeff_monomial_mul, one_mul]
    split
    · rename_i hj
      simp [g, coeff_apply, tsub_add_cancel_of_le hj, hp, Ne.symm hji]
    · rfl
  · simp

variable {S υ : Type*} [CommRing S]

/-- Formal ring homomorphisms preserving the origin are determined
on constants and variables, without extra continuity assumptions. -/
lemma ext_ringHom_of_cc [Finite σ]
    (F G : MvPowerSeries σ R →+* MvPowerSeries τ S)
    (hc : ∀ r, F (C r) = G (C r)) (hx : ∀ i, F (X i) = G (X i))
    (hp : ∀ i, constantCoeff (G (X i)) = 0) : F = G := by
  classical
  letI := Fintype.ofFinite σ
  apply RingHom.ext
  intro f
  ext d
  induction d using (measure degree).wf.induction generalizing f with
  | h d ih =>
    obtain ⟨g, hg⟩ := exists_sum_X f
    rw [hg]
    simp only [map_add, map_sum, map_mul, hc, hx, add_right_inj]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ hab
    by_cases ha : degree a = 0
    · simp [(degree_eq_zero_iff a).mp ha, hp]
    have hlt : degree b < degree d := by
      rw [← show a + b = d from Finset.mem_antidiagonal.mp hab, map_add]
      omega
    dsimp
    rw [ih _ hlt]

lemma ext_curry_ringHom_of_cc [Finite σ]
    (F G : MvPowerSeries σ R →+* MvPowerSeries υ (MvPowerSeries τ S))
    (hc : ∀ r, F (C r) = G (C r)) (hx : ∀ i, F (X i) = G (X i))
    (hp : ∀ i, constantCoeff (constantCoeff (G (X i))) = 0) : F = G := by
  let q := (curry τ υ S).symm.toAlgHom.toRingHom
  have h : q.comp F = q.comp G := by
    refine ext_ringHom_of_cc _ _ (by simp [hc]) (by simp [hx]) ?_
    intro i
    have hh := coeff_curry_symm 0 0 (G (X i))
    simpa only [sumElim_zero_zero, coeff_zero_eq_constantCoeff_apply, hp] using! hh
  exact RingHom.ext fun f =>
    (curry τ υ S).symm.injective (DFunLike.congr_fun h f)

@[simp] lemma curry_rename_inl [Finite σ] (f : MvPowerSeries σ R) :
    curry σ τ R (rename Sum.inl f) = C f := by
  have h : (curry σ τ R).toAlgHom.toRingHom.comp
      (rename Sum.inl).toRingHom = C := by
    apply ext_curry_ringHom_of_cc <;> simp
  exact DFunLike.congr_fun h f

@[simp] lemma curry_rename_inr [Finite τ] (f : MvPowerSeries τ R) :
    curry σ τ R (rename Sum.inr f) = map C f := by
  have h : (curry σ τ R).toAlgHom.toRingHom.comp
      (rename Sum.inr).toRingHom = map C := by
    apply ext_curry_ringHom_of_cc <;> simp
  exact DFunLike.congr_fun h f

/-- Extend a change of probe variables, leaving packet variables fixed. -/
@[expose] def extendInl [Finite υ] (τ : Type*) (a : σ → MvPowerSeries υ R) :
    σ ⊕ τ → MvPowerSeries (υ ⊕ τ) R :=
  Sum.elim (fun i => rename Sum.inl (a i)) (fun j => X (.inr j))

lemma cc_extendInl [Finite υ] {a : σ → MvPowerSeries υ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (i : σ ⊕ τ) :
    constantCoeff (extendInl τ a i) = 0 := by
  cases i <;> simp [extendInl, ha]

lemma curry_subst_extendInl [Finite σ] [Finite υ] [Finite τ]
    {a : σ → MvPowerSeries υ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries (σ ⊕ τ) R) :
    curry υ τ R (subst (extendInl τ a) f) =
      map (substAlgHom (hasSubst_of_constantCoeff_zero ha)).toRingHom (curry σ τ R f) := by
  have hs := hasSubst_of_constantCoeff_zero ha
  have ht := hasSubst_of_constantCoeff_zero (cc_extendInl (τ := τ) ha)
  have h : (curry υ τ R).toAlgHom.toRingHom.comp (substAlgHom ht).toRingHom =
      (map (substAlgHom hs).toRingHom).comp (curry σ τ R).toAlgHom.toRingHom := by
    apply ext_curry_ringHom_of_cc
    · simp
    · rintro (_ | _) <;> simp [subst_X hs, subst_X ht] <;> simp [extendInl]
    · rintro (_ | _) <;> simp [subst_X hs, ha]
  rw [← substAlgHom_apply ht]
  exact DFunLike.congr_fun h f

lemma subst_zero_inl [Finite σ] [Finite τ] (f : MvPowerSeries (σ ⊕ τ) R) :
    subst (Sum.elim (fun _ => 0) X) f =
      map constantCoeff (curry σ τ R f) := by
  have hs : HasSubst (Sum.elim (fun _ : σ => 0) (X : τ → MvPowerSeries τ R)) :=
    hasSubst_of_constantCoeff_zero (by rintro (_ | _) <;> simp)
  have h : (substAlgHom hs).toRingHom =
      (map constantCoeff).comp (curry σ τ R).toAlgHom.toRingHom := by
    apply ext_ringHom_of_cc
    · simp
    · rintro (_ | _) <;> simp [subst_X hs]
    · rintro (_ | _) <;> simp
  rw [← substAlgHom_apply hs]
  exact DFunLike.congr_fun h f

lemma coeff_subst_zero_inl [Finite σ] [Finite τ] (f : MvPowerSeries (σ ⊕ τ) R)
    (b : τ →₀ ℕ) :
    coeff b (subst (Sum.elim (fun _ => 0) X) f : MvPowerSeries τ R) =
      coeff (sumElim 0 b) f := by
  rw [subst_zero_inl, coeff_map, ← coeff_coeff_curry,
    coeff_zero_eq_constantCoeff_apply]

end MvPowerSeries
