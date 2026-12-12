module

public import OAI.NumberTheory.Transcendence.Arith.Places
public import OAI.NumberTheory.Transcendence.Arith.SUnit
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Equivariant S-unit theorem

For number fields, the S-units tensored with ℚ give the augmentation representation
on the S-places. We provide a family of S-units with logarithmic sign conditions
proving this; at infinity we use the ordinary units of the Mathlib proof of Dirichlet's
unit theorem. The upper bound on rank (and finite generation) follows by mapping to
divisors, with kernel the ordinary units.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

public section

open NumberField Module TensorProduct Function
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {S : Set Nat.Primes}

instance : Nonempty (places K S) :=
  (inferInstance : Nonempty (InfinitePlace K)).map fun v ↦ ⟨_, inf_mem_places v⟩

namespace SUnits

private lemma upper (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)
    [_root_.Finite (places K S)] :
    Module.Finite ℤ (Additive (SUnits K S)) ∧
    finrank ℤ (Additive (SUnits K S)) + 1 ≤ Nat.card (places K S) := by
  let J := {v : FinPlace K // v.resPrime ∈ S}
  let e : InfinitePlace K ⊕ J ≃ places K S :=
    { toFun
      | .inl v => ⟨_, inf_mem_places v⟩
      | .inr w => ⟨.fin w.1, w.2⟩
      invFun
      | ⟨.inf v, _⟩ => .inl v
      | ⟨.fin v, hv⟩ => .inr ⟨v, hv⟩
      left_inv := by rintro (_|_) <;> rfl
      right_inv := by rintro ⟨_|_,_⟩ <;> rfl }
  have : _root_.Finite (InfinitePlace K ⊕ J) := Finite.of_equiv _ e.symm
  have : _root_.Finite J := Finite.of_injective Sum.inr (Sum.inr_injective (α := InfinitePlace K))
  let d₀ (x : Additive (SUnits K S)) (w : J) :=
    (w.1.valuation K x.toMul.val.val).log
  have hd₀ (x) (w : J) : w.1.abv x.toMul.val = w.1.step ^ d₀ x w :=
    w.1.abv_eq_step (Units.ne_zero _)
  have hd₁ (x y) : d₀ (x+y) = d₀ x + d₀ y := by
    ext w
    apply (zpow_right_strictMono₀ w.1.one_lt_step).injective
    beta_reduce
    rw [Pi.add_apply, zpow_add₀ w.1.step_pos.ne', ← hd₀, ← hd₀, ← hd₀]
    exact map_mul _ _ _
  let d := (AddMonoidHom.mk' d₀ hd₁).toIntLinearMap
  have hmem (x : d.ker) : x.val.toMul.val ∈ SUnits K ∅ := by
    intro v _
    by_cases hv : v.resPrime ∈ S
    · have hd : d₀ x.val = 0 := x.property
      simpa [hd] using hd₀ x.val ⟨v,hv⟩
    exact x.val.toMul.property _ hv
  let f : d.ker →ₗ[ℤ] Additive (SUnits K ∅) :=
    (AddMonoidHom.mk' (fun x ↦ Additive.ofMul ⟨_, hmem x⟩) (by intros; rfl)).toIntLinearMap
  have hf : Injective f :=
    fun _ _ h ↦ Subtype.ext (Additive.toMul.injective
      (Subtype.ext (congrArg (fun x ↦ x.toMul.val) h)))
  let i : Additive (SUnits K ∅) ≃ₗ[ℤ] Additive (𝓞 K)ˣ :=
    AddEquiv.toIntLinearEquiv (MulEquiv.toAdditive (emptyEquiv (K := K)))
  let F := i.toLinearMap.comp f
  have hF : Injective F := i.injective.comp hf
  have : Module.Finite ℤ d.ker := Module.Finite.of_injective F hF
  have h : Module.Finite ℤ (Additive (SUnits K S)) :=
    Module.Finite.of_exact (f := d.ker.subtype) (by
      intro x; simp [Subtype.ext_iff]) d.surjective_rangeRestrict
  refine ⟨h, ?_⟩
  let := Fintype.ofFinite J
  rw [← d.ker.finrank_quotient_add_finrank, d.quotKerEquivRange.finrank_eq,
    ← Nat.card_congr e, Nat.card_sum]
  have h₁ := LinearMap.finrank_le_finrank_of_injective hF
  rw [Units.finrank_eq, Units.rank] at h₁
  have h₂ := d.range.finrank_le
  rw [finrank_fintype_fun_eq_card] at h₂
  have h₃ := Fintype.card_pos (α := InfinitePlace K)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

instance finite [_root_.Finite (places K S)] : Module.Finite ℤ (Additive (SUnits K S)) :=
  (upper K S).1

/-- The logarithmic embedding. -/
@[expose] def logMap : Additive (SUnits K S) →ₗ[ℤ] (places K S → ℝ) :=
  (AddMonoidHom.mk'
    (fun x w ↦ w.val.deg * Real.log (w.val.abv x.toMul.val)) (by
      intro x y
      ext w
      change _ * Real.log (w.val.abv (x.toMul.val * y.toMul.val : K)) = _ + _
      rw [map_mul, Real.log_mul (w.val.abv.pos x.toMul.val.ne_zero).ne'
        (w.val.abv.pos y.toMul.val.ne_zero).ne', mul_add])).toIntLinearMap

lemma logMap_apply (x : Additive (SUnits K S)) (w : places K S) :
    logMap x w = w.val.deg * Real.log (w.val.abv x.toMul.val) := rfl

lemma sum_logMap [Fintype (places K S)] (x : Additive (SUnits K S)) :
    ∑ w, logMap x w = 0 := by
  have h := congrArg Real.log (Place.finprod_abv_pow_deg x.toMul.val.ne_zero)
  rw [Real.log_one, Real.log_finprod (fun w ↦ pow_pos (w.abv.pos x.toMul.val.ne_zero) _)] at h
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.map
    (Function.Embedding.subtype (· ∈ places K S))), Finset.sum_map] at h
  · simpa [Real.log_pow, logMap_apply] using h
  intro w hw
  have : w ∈ places K S := by
    cases w with
    | inf => trivial
    | fin w =>
      by_contra hn
      apply hw
      simp [x.toMul.property w hn]
  exact Finset.mem_map.mpr ⟨⟨_, this⟩, Finset.mem_univ _, rfl⟩

private def down (g : K ≃+* K) (v : places K S) : places K S :=
  ⟨v.val.comap g.toRingHom, (comap_mem_places _ _).mpr v.property⟩

private lemma down_mul (g h : K ≃+* K) (v : places K S) :
    down (g*h) v = down h (down g v) :=
  Subtype.ext (Place.comap_comp _ g.toRingHom h.toRingHom)

private lemma down_one (v : places K S) : down 1 v = v :=
  Subtype.ext (Place.comap_id _)

private def unweighted (w : places K S) : Additive (SUnits K S) →+ ℝ :=
  AddMonoidHom.mk' (fun x ↦ Real.log (w.val.abv x.toMul.val)) (by
    intro x y
    change Real.log (w.val.abv (x.toMul.val * y.toMul.val : K)) = _
    rw [map_mul, Real.log_mul (w.val.abv.pos x.toMul.val.ne_zero).ne'
      (w.val.abv.pos y.toMul.val.ne_zero).ne'])

private def negRel (v w : places K S) : Prop :=
  (w.val.IsInf ∧ v.val.IsInf ∧ w ≠ v) ∨ (¬w.val.IsInf ∧ w = v)

private def zeroRel (v w : places K S) : Prop :=
  ¬w.val.IsInf ∧ w ≠ v

private def Good (v : places K S) (x : Additive (SUnits K S)) : Prop :=
  ∀ w, (negRel v w → unweighted w x < 0) ∧ (zeroRel v w → unweighted w x = 0)

private lemma existsGood (v : places K S) : ∃ x, Good v x := by
  rcases v with ⟨(v|v),hv⟩
  · obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit K v
    let x := emptyEquiv.symm u
    refine ⟨Additive.ofMul ⟨x.val, SUnits_mono (Set.empty_subset _) x.property⟩, ?_⟩
    rintro ⟨(w|w),hw⟩ <;> simp [negRel, zeroRel]
    · exact hu w
    change Real.log (w.abv x.val) = _
    rw [x.property w (Set.notMem_empty _), Real.log_one]
  · obtain ⟨a,n,h⟩ := v.exists_power_principal
    refine ⟨Additive.ofMul ⟨_, h.mem_SUnits hv⟩, ?_⟩
    rintro ⟨(w|w),hw⟩ <;> simp [negRel, zeroRel]
    constructor
    · rintro rfl
      exact Real.log_neg (w.abv.pos h.coe_ne_zero) h.abv_lt
    · intro hne
      change Real.log (w.abv a) = _
      rw [h.abv_ne hne, Real.log_one]

private def act (g : K ≃+* K) : Additive (SUnits K S) →+ Additive (SUnits K S) :=
  MonoidHom.toAdditive (map g.toRingHom)

private lemma existsFamily (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) :
    ∃ f : places K S → Additive (SUnits K S),
      (∀ v, Good v (f v)) ∧ ∀ g v, act g (f (down g v)) = f v := by
  have : _root_.Finite (K ≃+* K) :=
    Finite.of_injective (fun g ↦ g.toRingHom.toRatAlgHom)
      (fun _ _ h ↦ RingEquiv.ext (fun x ↦ DFunLike.congr_fun h x))
  let := Fintype.ofFinite (K ≃+* K)
  choose f hf using (existsGood (K := K) (S := S))
  refine ⟨fun v ↦ ∑ g : K ≃+* K, act g (f (down g v)), ?_, ?_⟩
  · intro v w
    have h₁ (g : K ≃+* K) (x : Additive (SUnits K S)) :
        unweighted w (act g x) = unweighted (down g w) x :=
      congrArg Real.log (Place.abv_comap g.toRingHom _ _).symm
    have h₂ (g : K ≃+* K) (v : places K S) : (down g v).val.IsInf ↔ v.val.IsInf := by
      simp [down]
    have h₃ (g : K ≃+* K) : Injective (down (S := S) g) :=
      LeftInverse.injective (g := down g⁻¹) (fun x ↦ by rw [← down_mul, mul_inv_cancel, down_one])
    simp only [map_sum, h₁]
    constructor
    · exact fun h ↦ Finset.sum_neg (fun g _ ↦ (hf _ _).1 (by
        simpa [negRel, h₂, (h₃ g).eq_iff] using h)) Finset.univ_nonempty
    · exact fun h ↦ Finset.sum_eq_zero (fun g _ ↦ (hf _ _).2 (by
        simpa [zeroRel, h₂, (h₃ g).eq_iff] using h))
  · intro g v
    simp only [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h ↦ ?_)
    rw [← down_mul]
    rfl

/-- An equivariant family, indexed by places over S and infinity. -/
def family (v : places K S) : SUnits K S :=
  ((existsFamily K S).choose v).toMul

lemma family_equivariant (g : K ≃+* K) {v w : places K S}
    (h : w.val.comap g.toRingHom = v.val) :
    map g.toRingHom (family v) = family w := by
  rw [← show down g w = v from Subtype.ext h]
  exact congrArg Additive.toMul ((existsFamily K S).choose_spec.2 g w)

variable [Fintype (places K S)]

lemma kernel_family (x : places K S → ℝ) (hx : ∑ v, x v = 0)
    (h : ∑ v, x v • logMap (Additive.ofMul (family v)) = 0) :
    x = 0 := by
  let A (v w : places K S) := logMap (Additive.ofMul (family v)) w
  have hneg (v w) (r : negRel v w) : A v w < 0 :=
    mul_neg_of_pos_of_neg (Nat.cast_pos.mpr w.val.deg_pos)
      (((existsFamily K S).choose_spec.1 v w).1 r)
  have hz (v w) (r : zeroRel v w) : A v w = 0 :=
    mul_eq_zero_of_right _ (((existsFamily K S).choose_spec.1 v w).2 r)
  have hr (w) : ∑ v, x v * A v w = 0 := by
    simpa [Finset.sum_apply] using congrFun h w
  have hi (v) (hv : x v ≠ 0) : v.val.IsInf := by
    by_contra hn
    specialize hr v
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (fun w _ hw ↦
      mul_eq_zero_of_right _ (hz w v ⟨hn, hw.symm⟩))] at hr
    exact mul_ne_zero hv (hneg v v (.inr ⟨hn, rfl⟩)).ne hr
  suffices ∀ v, x v ≤ 0 from funext (fun v ↦
    (Finset.sum_eq_zero_iff_of_nonpos (fun v _ ↦ this v)).mp hx v (Finset.mem_univ _))
  intro p
  by_contra! hp
  obtain ⟨q,hq⟩ : ∃ q, x q < 0 := by
    by_contra! hn
    exact (Finset.sum_pos' (fun i _ ↦ hn i) ⟨p,Finset.mem_univ _,hp⟩).ne' hx
  have hoff (v w) (hv : x v ≠ 0) (hw : w ≠ v) : A v w ≤ 0 := by
    by_cases hw' : w.val.IsInf
    · exact (hneg v w (.inl ⟨hw',hi v hv,hw⟩)).le
    exact (hz v w ⟨hw',hw⟩).le
  let r v := max (x v) 0
  have hr₀ (w) (hw : x w ≤ 0) (v) : r v * A v w ≤ 0 := by
    rcases le_or_gt (x v) 0 with hv | hv
    · simp [r, hv]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
      (hoff v w hv.ne' (ne_of_apply_ne x (hw.trans_lt hv).ne))
  have hr₁ (w) : ∑ v, r v * A v w ≤ 0 := by
    rcases le_or_gt (x w) 0 with hw | hw
    · exact Finset.sum_nonpos (fun v _ ↦ hr₀ w hw v)
    rw [← hr w]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rcases lt_or_ge (x v) 0 with hv | hv
    · exact mul_le_mul_of_nonpos_right (le_max_left _ _)
        (hoff v w hv.ne (ne_of_apply_ne x (hv.trans hw).ne'))
    · simp [r, hv]
  have hr₂ : ∑ v, r v * A v q < 0 :=
    Finset.sum_neg' (fun v _ ↦ hr₀ _ hq.le v) ⟨p, Finset.mem_univ _,
      mul_neg_of_pos_of_neg (hp.trans_le (le_max_left _ _))
        (hneg _ _ (.inl ⟨hi q hq.ne, hi p hp.ne', ne_of_apply_ne x (hq.trans hp).ne⟩))⟩
  apply (Finset.sum_neg' (fun w _ ↦ hr₁ w) ⟨q,Finset.mem_univ _,hr₂⟩).ne
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, A, sum_logMap]

/-- Equivariant comparison of augmented lattices. -/
@[expose] def augmented :
    (places K S → ℤ) →ₗ[ℤ] Additive (SUnits K S) × ℤ where
  toFun x := (∑ v, x v • Additive.ofMul (family v), ∑ v, x v)
  map_add' := by simp [add_zsmul, Finset.sum_add_distrib]
  map_smul' := by
    simp [mul_smul, Finset.mul_sum]
    intro m x
    symm
    exact Finset.smul_sum (r := m) (f := fun v ↦ x v • Additive.ofMul (family v))

lemma augmented_apply (x : places K S → ℤ) :
    augmented x = (∑ v, x v • Additive.ofMul (family v), ∑ v, x v) := rfl

lemma augmented_injective :
    Injective (augmented (K := K) (S := S)) := by
  refine (injective_iff_map_eq_zero augmented).mpr (fun x h ↦ ?_)
  rw [augmented_apply, Prod.ext_iff] at h
  have he := congrArg ⇑logMap h.1
  have e : (fun v ↦ (x v : ℝ)) = 0 := by
    apply kernel_family
    · exact_mod_cast h.2
    simpa only [map_sum, map_smul, Prod.fst_zero, map_zero, Int.cast_smul_eq_zsmul] using he
  ext v
  simpa using congrFun e v

end SUnits

set_option backward.isDefEq.respectTransparency.types false in
lemma rank_rationalize (A : Type*) [AddCommGroup A] :
    finrank ℚ (ℚ ⊗[ℤ] A) = finrank ℤ A := by
  rw [finrank, IsLocalization.rank_eq _ (nonZeroDivisors ℤ) le_rfl]
  have h := IsLocalization.tensorProduct_isLocalizedModule (M := A) (nonZeroDivisors ℤ) ℚ
  exact @IsLocalizedModule.finrank_eq ℤ A (ℚ ⊗[ℤ] A) _ _ _ _ _ _ _ h le_rfl

lemma rank_int_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] [Module.Finite ℤ B] :
    finrank ℤ (A × B) = finrank ℤ A + finrank ℤ B := by
  rw [← rank_rationalize, (prodRight ℤ ℚ ℚ A B).finrank_eq,
    finrank_prod, rank_rationalize, rank_rationalize]

lemma finite_quotient_of_rank {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (B : Submodule ℤ A) (h : finrank ℤ B = finrank ℤ A) :
    _root_.Finite (A ⧸ B) := by
  have : Module.Finite ℤ (A ⧸ B) := Module.Finite.of_surjective B.mkQ B.mkQ_surjective
  apply finite_of_fg_torsion
  apply finrank_eq_zero_iff_isTorsion.mp
  apply Nat.add_right_cancel
  exact B.finrank_quotient_add_finrank.trans (h.symm.trans (Nat.zero_add _).symm)

namespace SUnits

lemma rank (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)
    [_root_.Finite (places K S)] :
    finrank ℤ (Additive (SUnits K S)) + 1 = Nat.card (places K S) := by
  let := Fintype.ofFinite (places K S)
  apply (upper K S).2.antisymm
  have := LinearMap.finrank_le_finrank_of_injective
    (augmented_injective (K := K) (S := S))
  rwa [rank_int_prod, finrank_self, finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card] at this

variable [Fintype (places K S)]

lemma augmented_cokernel_finite :
    _root_.Finite ((Additive (SUnits K S) × ℤ) ⧸ (augmented (K := K) (S := S)).range) := by
  apply finite_quotient_of_rank
  rw [LinearMap.finrank_range_of_inj (augmented_injective (K := K) (S := S)),
    finrank_fintype_fun_eq_card, rank_int_prod, finrank_self, rank, Nat.card_eq_fintype_card]

/-- The augmentation submodule of functions on a finite set. -/
@[expose] def zeroSum (ι R : Type*) [Fintype ι] [CommRing R] : Submodule R (ι → R) :=
  LinearMap.ker (⟨⟨fun x ↦ ∑ i, x i, by simp [Finset.sum_add_distrib]⟩,
    by simp [Finset.mul_sum]⟩ : (ι → R) →ₗ[R] R)

lemma finrank_zeroSum (ι R : Type*) [Fintype ι] [Field R] [Nonempty ι] :
    finrank R (zeroSum ι R) + 1 = Nat.card ι := by
  unfold zeroSum
  generalize hf : (LinearMap.mk _ _ : (ι → R) →ₗ[R] R) = f
  have hs : Surjective f := by
    intro x
    refine ⟨Pi.single (Classical.ofNonempty : ι) x, ?_⟩
    rw [← hf]; simp [Pi.single_apply]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self, add_comm,
    finrank_fintype_fun_eq_card] at h
  rwa [Nat.card_eq_fintype_card]

private def send : zeroSum (places K S) ℚ →ₗ[ℚ] ℚ ⊗[ℤ] Additive (SUnits K S) where
  toFun x := ∑ v, x.val v ⊗ₜ Additive.ofMul (family v)
  map_add' := by simp [add_tmul, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum, smul_tmul']

private lemma send_bijective : Bijective (send (K := K) (S := S)) := by
  have hi : Injective (send (K := K) (S := S)) := by
    refine (injective_iff_map_eq_zero send).mpr (fun x hx ↦ Subtype.ext ?_)
    have h : (fun v ↦ (x.val v : ℝ)) = 0 := by
      apply kernel_family
      · exact_mod_cast show ∑ v, x.val v = 0 from x.property
      · simpa only [send, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
          LinearMap.liftBaseChange_tmul, map_zero, Rat.cast_smul_eq_qsmul] using
          congrArg ⇑((logMap (K := K) (S := S)).liftBaseChange ℚ) hx
    ext v
    simpa using congrFun h v
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  apply Nat.add_right_cancel (m := 1)
  rw [finrank_zeroSum, rank_rationalize, rank]

/-- S-unit theorem over ℚ. -/
def familyEquiv :
    zeroSum (places K S) ℚ ≃ₗ[ℚ] ℚ ⊗[ℤ] Additive (SUnits K S) :=
  LinearEquiv.ofBijective send send_bijective

lemma familyEquiv_apply (x : zeroSum (places K S) ℚ) :
    familyEquiv x = ∑ v, x.val v ⊗ₜ Additive.ofMul (family v) := by rfl

lemma span_logMap :
    Submodule.span ℝ (Set.range (logMap (K := K) (S := S))) = zeroSum (places K S) ℝ := by
  let V := zeroSum (places K S) ℝ
  have hi (u : Additive (SUnits K S)) : logMap u ∈ V := sum_logMap u
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hi)) ?_
  let f : Module.End ℝ V :=
    { toFun := fun x ↦ ⟨∑ v, x.val v • logMap (Additive.ofMul (family v)),
        V.sum_mem (fun _ _ ↦ V.smul_mem _ (hi _))⟩
      map_add' := by intros; apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; apply Subtype.ext; simp [mul_smul, Finset.smul_sum] }
  have hs : Surjective f :=
    LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero f).mpr (fun x hx ↦
      Subtype.ext (kernel_family _ x.property (congrArg Subtype.val hx))))
  intro x hx
  obtain ⟨y,hy⟩ := hs ⟨x,hx⟩
  rw [← show (f y).val = x from congrArg Subtype.val hy]
  exact Submodule.sum_mem _ (fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))

end SUnits
end
end OAI.NumberTheory.Transcendence.Arith
