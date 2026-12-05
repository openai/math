module
public import OAI.Yamabe.Fredholm.OrientationMaps
import Mathlib.GroupTheory.Perm.Fin

namespace OAI

/-!
# Product orientations

The usual associativity and graded-commutativity laws hold.
-/

public section

namespace Yamabe.Fredholm

theorem SignEquiv.sdiv₂ {A B C : Type*} [Torsor ℤˣ A] [Torsor ℤˣ B] [Torsor ℤˣ C]
    (f : A →ₛ B →ₛ C) (a : A) (b : B) (a' : A) (b' : B) :
    f a b /ₛ f a' b' = (a /ₛ a') * (b /ₛ b') := by
  rw [← eq_smul_iff_sdiv_eq, mul_smul, ← (f a').map_smul]
  rw [sdiv_smul, ← SignEquiv.smul_apply, ← f.map_smul, sdiv_smul]

namespace LinearOrientation

open Module

variable {V W U Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
  {n m k : ℕ}

@[simp]
theorem basisProd_castAdd (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) (i : Fin n) :
    basisProd b c (Fin.castAdd m i) = (b i, 0) := by
  simp [basisProd]

@[simp]
theorem basisProd_natAdd (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) (i : Fin m) :
    basisProd b c (Fin.natAdd n i) = (0, c i) := by
  simp [basisProd]

theorem basisProd_map (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W)
    (e : V ≃ₗ[ℝ] U) (f : W ≃ₗ[ℝ] Z) :
    (basisProd b c).map (e.prodCongr f) = basisProd (b.map e) (c.map f) := by
  ext i : 1
  cases i using Fin.addCases <;> simp

private theorem prod_map_self [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (e : V ≃ₗ[ℝ] V) (f : W ≃ₗ[ℝ] W) (a : LinearOrientation V) (b : LinearOrientation W) :
    prod (map e a) (map f b) = map (e.prodCongr f) (prod a b) := by
  rw [map_eq_sign_smul (e.prodCongr f), eq_smul_iff_sdiv_eq, SignEquiv.sdiv₂, sdiv_map_eq_sign,
      sdiv_map_eq_sign, LinearEquiv.coe_prodCongr, LinearMap.det_prodMap,
      sign_mul (LinearEquiv.isUnit_det' e).ne_zero (LinearEquiv.isUnit_det' f).ne_zero]

private theorem auxFin (b : Basis (Fin n) ℝ V) :
    finrank ℝ V = n := by
  simpa using finrank_eq_card_basis b

theorem prod_basis (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) :
    prod (basis b) (basis c) = basis (basisProd b c) := by
  have hv : FiniteDimensional ℝ V := Module.Finite.of_basis b
  have hw : FiniteDimensional ℝ W := Module.Finite.of_basis c
  obtain rfl := auxFin b
  obtain rfl := auxFin c
  have hp : prod (basis (finBasis ℝ V)) (basis (finBasis ℝ W)) =
      basis (basisProd (finBasis ℝ V) (finBasis ℝ W)) := by
    rw [basis_finBasis, basis_finBasis, prod, SignEquiv.pair_self, SignEquiv.pair_self,
      dite_eq_left hv, dite_eq_left hw]
  let e := (finBasis ℝ V).equiv b (.refl _)
  let f := (finBasis ℝ W).equiv c (.refl _)
  have hb : b = (finBasis ℝ V).map e := by ext; simp [e]
  have hc : c = (finBasis ℝ W).map f := by ext; simp [f]
  rw [hb, hc, ← map_basis, ← map_basis, prod_map_self, hp, map_basis, basisProd_map]

/-- Represent any orientation as a sign times a standard basis orientation. -/
theorem exists_smul_finBasis [FiniteDimensional ℝ V] (a : LinearOrientation V) :
    ∃ s : ℤˣ, a = s • basis (finBasis ℝ V) :=
  ⟨_, (sdiv_smul _ _).symm⟩

theorem map_prodCongr [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (e : V ≃ₗ[ℝ] U) (f : W ≃ₗ[ℝ] Z) (a : LinearOrientation V) (b : LinearOrientation W) :
    map (e.prodCongr f) (prod a b) = prod (map e a) (map f b) := by
  obtain ⟨s, rfl⟩ := exists_smul_finBasis a
  obtain ⟨t, rfl⟩ := exists_smul_finBasis b
  simp only [SignEquiv.map_smul, SignEquiv.smul_apply, prod_basis, map_basis, basisProd_map]

theorem fmap_prodMap [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {f : V →ₗ[ℝ] U} {g : W →ₗ[ℝ] Z}
    (hf : Function.Bijective f) (hg : Function.Bijective g) (a : LinearOrientation V) (b : LinearOrientation W) :
    fmap (f.prodMap g) (prod a b) = prod (fmap f a) (fmap g b) := by
  rw [fmap_of_bijective hf, fmap_of_bijective hg, ← map_prodCongr, ← fmap_toLinearMap,
    LinearEquiv.coe_prodCongr]
  rfl

/-! ### Associativity -/

/-- Compatibility with basis equality up to canonical reindexing. -/
theorem basis_congr_cast {b : Basis (Fin n) ℝ V} {c : Basis (Fin m) ℝ V}
    (h : n = m) (e : ∀ i, b i = c (Fin.cast h i)) :
    basis b = basis c := by
  subst m
  congr 1
  ext i
  exact e i

private theorem basis_assoc
    (a : Basis (Fin n) ℝ U) (b : Basis (Fin m) ℝ V) (c : Basis (Fin k) ℝ W) :
    basis ((basisProd (basisProd a b) c).map (.prodAssoc ℝ U V W)) =
      basis (basisProd a (basisProd b c)) := by
  have h := Nat.add_assoc n m k
  apply basis_congr_cast h
  refine Fin.addCases (Fin.addCases (fun i => ?U) (fun i => ?V)) (fun i => ?W)
  case U =>
    rw [show Fin.cast h (Fin.castAdd k (Fin.castAdd m i)) =
        Fin.castAdd (m+k) i from rfl]
    simp
  case V =>
    rw [show Fin.cast h (Fin.castAdd k (Fin.natAdd n i)) =
        Fin.natAdd n (Fin.castAdd k i) from rfl]
    simp
  · rw [show Fin.cast h (Fin.natAdd (n+m) i) =
        Fin.natAdd n (Fin.natAdd m i) by ext; simp [Nat.add_assoc]]
    simp

theorem map_prodAssoc [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (a : LinearOrientation U) (b : LinearOrientation V) (c : LinearOrientation W) :
    map (.prodAssoc ℝ U V W) (prod (prod a b) c) = prod a (prod b c) := by
  obtain ⟨s, rfl⟩ := exists_smul_finBasis a
  obtain ⟨t, rfl⟩ := exists_smul_finBasis b
  obtain ⟨r, rfl⟩ := exists_smul_finBasis c
  simp only [SignEquiv.map_smul, SignEquiv.smul_apply, prod_basis, map_basis, basis_assoc]

theorem map_prodAssoc_symm
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (a : LinearOrientation U) (b : LinearOrientation V) (c : LinearOrientation W) :
    map (LinearEquiv.prodAssoc ℝ U V W).symm (prod a (prod b c)) = prod (prod a b) c := by
  rw [← map_prodAssoc, map_symm_map]

/-! ### Zero spaces -/

theorem map_prodUnique [FiniteDimensional ℝ V] [Unique W] (a : LinearOrientation V) :
    map .prodUnique (prod a (pos W)) = a := by
  obtain ⟨s, rfl⟩ := exists_smul_finBasis a
  rw [SignEquiv.map_smul, SignEquiv.smul_apply, SignEquiv.map_smul, ← basis_fin_zero (Basis.empty W),
      prod_basis, map_basis]
  congr 1
  apply basis_congr_cast rfl
  intro i
  rw [show i = Fin.castAdd 0 (i : Fin (finrank ℝ V)) from rfl, Basis.map_apply,
      basisProd_castAdd]
  rfl

theorem map_uniqueProd [Unique V] [FiniteDimensional ℝ W] (b : LinearOrientation W) :
    map .uniqueProd (prod (pos V) b) = b := by
  obtain ⟨s, rfl⟩ := exists_smul_finBasis b
  rw [SignEquiv.map_smul, SignEquiv.map_smul, ← basis_fin_zero (Basis.empty V), prod_basis, map_basis]
  congr 1
  symm
  apply basis_congr_cast (Nat.zero_add _).symm
  intro i
  rw [show Fin.cast (Nat.zero_add _).symm i = Fin.natAdd 0 i by ext; simp,
      Basis.map_apply, basisProd_natAdd]
  rfl

private abbrev uniqueOfSubsingleton (X : Type*) [Subsingleton X] [Zero X] :
    Unique X := ⟨⟨0⟩, fun _ => Subsingleton.elim ..⟩

theorem fmap_fst [FiniteDimensional ℝ V] [Subsingleton W] (a : LinearOrientation V) :
    fmap (.fst ℝ V W) (prod a (pos W)) = a := by
  let := uniqueOfSubsingleton W
  rw [show LinearMap.fst ℝ V W = LinearEquiv.prodUnique.toLinearMap from rfl,
      fmap_toLinearMap, map_prodUnique]

theorem fmap_snd [Subsingleton V] [FiniteDimensional ℝ W] (b : LinearOrientation W) :
    fmap (.snd ℝ V W) (prod (pos V) b) = b := by
  let := uniqueOfSubsingleton V
  rw [show LinearMap.snd ℝ V W = LinearEquiv.uniqueProd.toLinearMap from rfl,
      fmap_toLinearMap, map_uniqueProd]

theorem fmap_inl [FiniteDimensional ℝ V] [Subsingleton W] (a : LinearOrientation V) :
    fmap (.inl ℝ V W) a = prod a (pos W) := by
  let := uniqueOfSubsingleton W
  rw [show LinearMap.inl ℝ V W = LinearEquiv.prodUnique.symm.toLinearMap from rfl,
      fmap_toLinearMap, map_symm, SignEquiv.symm_apply_eq, map_prodUnique]

theorem fmap_inr [Subsingleton V] [FiniteDimensional ℝ W] (b : LinearOrientation W) :
    fmap (.inr ℝ V W) b = prod (pos V) b := by
  let := uniqueOfSubsingleton V
  rw [show LinearMap.inr ℝ V W = LinearEquiv.uniqueProd.symm.toLinearMap from rfl,
      fmap_toLinearMap, map_symm, SignEquiv.symm_apply_eq, map_uniqueProd]

theorem prod_pos_of_subsingleton [Subsingleton V] [Subsingleton W] :
    prod (pos V) (pos W) = pos _ := by
  rw [← basis_fin_zero (Basis.empty V), ← basis_fin_zero (Basis.empty W), prod_basis]
  exact basis_fin_zero _

/-! ### Commutativity -/

private theorem rot_val (k : ℕ) (i : Fin n) :
    ((finRotate n ^ k) i).val = (i.val + k) % n := by
  have := i.neZero
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
        ← Nat.add_mod, Nat.add_assoc]

theorem sign_finAddFlip (n m : ℕ) :
    Equiv.Perm.sign (finAddFlip.trans (finCongr (Nat.add_comm m n))) = (-1) ^ (n * m) := by
  have hf : finAddFlip.trans (finCongr (Nat.add_comm m n)) = finRotate (n+m) ^ m := by
    apply Equiv.ext
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · apply Fin.ext
      rw [Equiv.trans_apply, finAddFlip_apply_castAdd, finCongr_apply, Fin.val_cast,
          Fin.val_natAdd, rot_val, Fin.val_castAdd, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    · apply Fin.ext
      rw [Equiv.trans_apply, finAddFlip_apply_natAdd, finCongr_apply, Fin.val_cast,
          Fin.val_castAdd, rot_val, Fin.val_natAdd, show n + i.val + m = i.val + (n+m) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hf, map_pow, sign_finRotate, ← pow_mul]
  cases m with
  | zero => simp
  | succ m =>
    rw [← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_mul, pow_add,
        (Nat.even_mul_succ_self m).neg_one_pow, mul_one]

theorem basis_reindex_finAddFlip (b : Basis (Fin (n+m)) ℝ V) :
    basis (b.reindex finAddFlip) = (-1 : ℤˣ) ^ (n*m) • basis b := by
  rw [← sign_finAddFlip, ← basis_reindex,
      ← basis_reindex_finCongr (b.reindex finAddFlip) (Nat.add_comm m n)]
  congr 1
  ext
  simp

private theorem basis_comm (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ W) :
    basis ((basisProd b c).map (.prodComm ℝ V W)) =
      (-1 : ℤˣ) ^ (n*m) • basis (basisProd c b) := by
  rw [Nat.mul_comm, ← basis_reindex_finAddFlip]
  congr 1
  ext i : 1
  cases i using Fin.addCases <;> simp [finAddFlip]

theorem map_prodComm [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (a : LinearOrientation V) (b : LinearOrientation W) :
    map (.prodComm ℝ V W) (prod a b) =
      (-1 : ℤˣ) ^ (finrank ℝ V * finrank ℝ W) • prod b a := by
  obtain ⟨s, rfl⟩ := exists_smul_finBasis a
  obtain ⟨t, rfl⟩ := exists_smul_finBasis b
  simp only [SignEquiv.map_smul, SignEquiv.smul_apply, prod_basis, map_basis, basis_comm, ← mul_smul]
  congr 1
  ac_rfl

end LinearOrientation

end Yamabe.Fredholm

end

end OAI
