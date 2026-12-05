module

public import OAI.Yamabe.Fredholm.Orientation

namespace OAI

/-!
# Basic orientation
-/

public section

namespace Yamabe.Fredholm.LinearOrientation

open Module

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {n : ℕ}

section sign
variable {x y : ℝ}

theorem sign_of_pos (hx : 0 < x) : sign x = 1 := ite_eq_left hx

theorem sign_of_neg (hx : x < 0) : sign x = -1 := ite_eq_right (not_lt_of_ge hx.le)

@[simp]
theorem sign_one : sign 1 = 1 := sign_of_pos zero_lt_one

theorem sign_eq_one_iff : sign x = 1 ↔ 0 < x := by
  constructor
  · intro h
    by_contra hx
    rw [sign, ite_eq_right hx] at h
    exact (by decide : (-1 : ℤˣ) ≠ 1) h
  · exact sign_of_pos

theorem sign_mul (hx : x ≠ 0) (hy : y ≠ 0) : sign (x*y) = sign x * sign y := by
  rcases lt_or_gt_of_ne hx with h | h <;> rcases lt_or_gt_of_ne hy with g | g
  · rw [sign_of_neg h, sign_of_neg g, sign_of_pos (mul_pos_of_neg_of_neg h g)]; rfl
  · rw [sign_of_neg h, sign_of_pos g, sign_of_neg (mul_neg_of_neg_of_pos h g)]; rfl
  · rw [sign_of_pos h, sign_of_neg g, sign_of_neg (mul_neg_of_pos_of_neg h g)]; rfl
  · rw [sign_of_pos h, sign_of_pos g, sign_of_pos (mul_pos h g)]; rfl

end sign

/-- The comparison sign of two bases is the sign of the determinant of
the basis change. -/
theorem sdiv_basis (b c : Basis (Fin n) ℝ V) :
    basis c /ₛ basis b = sign (b.det c) := by
  rw [← eq_smul_iff_sdiv_eq, basis, basis]
  rw [← mul_smul, mul_comm, ← sign_mul (Basis.isUnit_det _ b).ne_zero (b.isUnit_det c).ne_zero,
    Basis.det_mul_det]

theorem basis_eq_iff (b c : Basis (Fin n) ℝ V) :
    basis c = basis b ↔ 0 < b.det c := by
  rw [← sdiv_eq_one_iff_eq, sdiv_basis, sign_eq_one_iff]

theorem basis_finBasis [FiniteDimensional ℝ V] :
    basis (finBasis ℝ V) = pos V := by
  rw [basis]
  simp [Basis.det_self]

@[simp]
theorem basis_reindex_finCongr {m : ℕ} (b : Basis (Fin n) ℝ V) (h : n = m) :
    basis (b.reindex (finCongr h)) = basis b := by subst m; simp

theorem map_basis (e : V ≃ₗ[ℝ] W) (b : Basis (Fin n) ℝ V) :
    map e (basis b) = basis (b.map e) := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  have h : finrank ℝ V = n :=
    (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  subst n
  rw [map, dite_eq_left (by infer_instance : FiniteDimensional ℝ V), SignEquiv.pair_apply,
      ← basis_finBasis, sdiv_basis]
  rw [eq_comm, eq_smul_iff_sdiv_eq, sdiv_basis, Basis.det_map]
  rw [show ⇑e.symm ∘ ⇑(b.map e) = b from funext fun i => by simp]

private theorem map_pos_infinite (e : V ≃ₗ[ℝ] W)
    (h : ¬ FiniteDimensional ℝ V) : map e (pos V) = pos W := by
  rw [map, dite_eq_right h, SignEquiv.pair_self]

theorem map_trans (e : U ≃ₗ[ℝ] V) (f : V ≃ₗ[ℝ] W) :
    map (e.trans f) = (map e).trans (map f) := by
  by_cases h : FiniteDimensional ℝ U
  · apply SignEquiv.ext_at (basis (finBasis ℝ U))
    rw [SignEquiv.trans_apply, map_basis, map_basis, map_basis]
    congr 1
  · apply SignEquiv.ext_at (pos U)
    rw [SignEquiv.trans_apply, map_pos_infinite _ h, map_pos_infinite _ h,
      map_pos_infinite _ (fun _ => h e.symm.finiteDimensional)]

@[simp]
theorem map_trans_apply (e : U ≃ₗ[ℝ] V) (f : V ≃ₗ[ℝ] W) (o : LinearOrientation U) :
    map (e.trans f) o = map f (map e o) := by rw [map_trans]; rfl

@[simp]
theorem map_refl :
    map (LinearEquiv.refl ℝ V) = SignEquiv.refl (LinearOrientation V) := by
  ext o
  apply (map (.refl ℝ V)).injective
  rw [← map_trans_apply, SignEquiv.refl_apply]
  rfl

theorem map_symm (e : V ≃ₗ[ℝ] W) :
    map e.symm = (map e).symm := by
  ext o
  rw [SignEquiv.eq_symm_apply, ← map_trans_apply]
  simp

@[simp]
theorem map_symm_map (e : V ≃ₗ[ℝ] W) (o : LinearOrientation V) :
    map e.symm (map e o) = o := by rw [map_symm, SignEquiv.symm_apply_apply]

@[simp]
theorem map_map_symm (e : V ≃ₗ[ℝ] W) (o : LinearOrientation W) :
    map e (map e.symm o) = o := by rw [map_symm, SignEquiv.apply_symm_apply]

/-- Determinant sign formula. -/
theorem sdiv_map_eq_sign (e : V ≃ₗ[ℝ] V) (o : LinearOrientation V) :
    map e o /ₛ o = sign (LinearMap.det e.toLinearMap) := by
  have go (a : LinearOrientation V) : map e o /ₛ o = map e a /ₛ a :=
    (SignEquiv.apply_sdiv (map e) (.refl _) o).trans (SignEquiv.apply_sdiv _ _ a).symm
  by_cases h : FiniteDimensional ℝ V
  · let b := finBasis ℝ V
    rw [go (basis b), map_basis, sdiv_basis]
    rw [show ⇑(b.map e) = ⇑e.toLinearMap ∘ b from funext fun i => by simp,
      b.det_comp, b.det_self, mul_one]
  · rw [go (pos V), map_pos_infinite _ h, sdiv_self,
      LinearMap.det_eq_one_of_not_module_finite h, sign_one]

theorem map_eq_iff (e : V ≃ₗ[ℝ] V) (o : LinearOrientation V) :
    map e o = o ↔ 0 < LinearMap.det e.toLinearMap := by
  rw [← sdiv_eq_one_iff_eq, sdiv_map_eq_sign, sign_eq_one_iff]

theorem map_eq_sign_smul (e : V ≃ₗ[ℝ] V) (o : LinearOrientation V) :
    map e o = sign (LinearMap.det e.toLinearMap) • o :=
  (eq_smul_iff_sdiv_eq ..).mpr (sdiv_map_eq_sign e o)

theorem fmap_of_bijective {f : V →ₗ[ℝ] W} (h : Function.Bijective f) :
    fmap f = map (.ofBijective f h) := by rw [fmap, dite_eq_left h]

@[simp]
theorem fmap_toLinearMap (e : V ≃ₗ[ℝ] W) :
    fmap e.toLinearMap = map e := by
  rw [fmap_of_bijective e.bijective]
  congr 1
  ext; rfl

theorem fmap_comp {f : V →ₗ[ℝ] W} {g : U →ₗ[ℝ] V}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    fmap (f.comp g) = (fmap g).trans (fmap f) := by
  rw [fmap_of_bijective (f := f.comp g) (hf.comp hg),
      fmap_of_bijective hf, fmap_of_bijective hg, ← map_trans]
  congr 1
  ext; rfl

theorem fmap_comp_apply {f : V →ₗ[ℝ] W} {g : U →ₗ[ℝ] V}
    (hf : Function.Bijective f) (hg : Function.Bijective g) (o : LinearOrientation U) :
    fmap (f.comp g) o = fmap f (fmap g o) := by rw [fmap_comp hf hg]; rfl

@[simp]
theorem fmap_id : fmap (V := V) LinearMap.id = .refl _ :=
  (fmap_toLinearMap (.refl ℝ V)).trans map_refl

theorem sdiv_fmap_eq_sign {f : V →ₗ[ℝ] V} (h : Function.Bijective f) (o : LinearOrientation V) :
    fmap f o /ₛ o = sign (LinearMap.det f) := by
  rw [fmap_of_bijective h, sdiv_map_eq_sign]
  rfl

theorem fmap_eq_iff {f : V →ₗ[ℝ] V} (h : Function.Bijective f) (o : LinearOrientation V) :
    fmap f o = o ↔ 0 < LinearMap.det f := by
  rw [← sdiv_eq_one_iff_eq, sdiv_fmap_eq_sign h, sign_eq_one_iff]

theorem fmap_eq_sign_smul {f : V →ₗ[ℝ] V} (h : Function.Bijective f) (o : LinearOrientation V) :
    fmap f o = sign (LinearMap.det f) • o :=
  (eq_smul_iff_sdiv_eq ..).mpr (sdiv_fmap_eq_sign h o)

/-! ### Dimension zero -/

theorem basis_eq_pos_of_subsingleton [Subsingleton V] (b : Basis (Fin n) ℝ V) :
    basis b = pos V := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  have h := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  subst n
  rw [show b = finBasis ℝ V by ext; exact Subsingleton.elim .., basis_finBasis]

@[simp]
theorem basis_fin_zero (b : Basis (Fin 0) ℝ V) : basis b = pos V := by
  rw [basis]
  simp [Basis.det_isEmpty]

theorem map_pos_of_subsingleton [Subsingleton V] (e : V ≃ₗ[ℝ] W) :
    map e (pos V) = pos W := by
  rw [← basis_fin_zero (Basis.empty V), map_basis, basis_fin_zero]

theorem fmap_pos_of_subsingleton [Subsingleton V] (f : V →ₗ[ℝ] W) :
    fmap f (pos V) = pos W := by
  by_cases h : Function.Bijective f
  · rw [fmap_of_bijective h, map_pos_of_subsingleton]
  · rw [fmap, dite_eq_right h, SignEquiv.pair_self]

@[simp]
theorem standard_zero : standard 0 = pos _ := basis_fin_zero _

@[simp]
theorem euclidean_zero : euclidean 0 = pos _ := by
  rw [euclidean, standard_zero, map_pos_of_subsingleton]

/-! ### Reindexing -/

theorem basis_reindex (b : Basis (Fin n) ℝ V) (p : Equiv.Perm (Fin n)) :
    basis (b.reindex p) = p.sign • basis b := by
  rw [eq_smul_iff_sdiv_eq, sdiv_basis,
    show ⇑(b.reindex p) = b ∘ p.symm from funext fun _ => by simp,
    AlternatingMap.map_perm, Basis.det_self, Equiv.Perm.sign_symm]
  rcases Int.units_eq_one_or p.sign with h | h
  · rw [h, one_smul, sign_one]
  · rw [h]
    apply sign_of_neg
    change (-1 : ℤ) • (1 : ℝ) < 0
    simp

end Yamabe.Fredholm.LinearOrientation

end

end OAI
