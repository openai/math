module

public import OAI.NumberTheory.Transcendence.Geo.Wedge.Basis
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! # Contraction on exterior powers

* `Wedge.prepend` is left multiplication by a vector;
  `Wedge.contract` is left contraction into a wedge power.
* `Wedge.contractHom` contracts a dual factor,
  given a linear map from vector module to wedge degree p,
  to get an element of degree p-1.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Wedge
open Module

variable {R : Type*} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {n : ℕ}

def prepend (n : ℕ) : M →ₗ[R] Wedge R n M →ₗ[R] Wedge R (n+1) M :=
  mul (Nat.add_comm 1 n) ∘ₗ (oneEquiv R M).symm.toLinearMap

@[simp]
lemma val_prepend (x : M) (v : Wedge R n M) :
    val (prepend n x v) = ExteriorAlgebra.ι R x * val v := by simp [prepend]

lemma wedge_eq_prepend (v : Fin (n+1) → M) :
    wedge R (n+1) v = prepend n (v 0) (wedge R n (Fin.tail v)) :=
  wedge_succ v

@[elab_as_elim]
lemma prepend_induction (motive : Wedge R (n+1) M → Prop)
    (prep : ∀ x v, motive (prepend n x v))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (v : Wedge R (n+1) M) : motive v := by
  suffices ∀ r : R, motive (r • v) from one_smul R v ▸ this 1
  induction v using induction with
  | zero => intro r; simpa using prep (0 : M) (0 : Wedge R n M)
  | ι w => intro r; rw [wedge_eq_prepend, ← map_smul]; exact prep ..
  | add x y hx hy => intro r; rw [smul_add]; exact add _ _ (hx _) (hy _)
  | smul c x hx => intro r; rw [smul_smul]; exact hx _

lemma prepend_zero (x : M) (v : Wedge R 0 M) :
    prepend 0 x v = zeroEquiv R M v • (oneEquiv R M).symm x :=
  mul_zero_right ..

@[simp]
lemma prepend_sq (x : M) (v : Wedge R n M) :
    prepend _ x (prepend n x v) = 0 := by
  apply val_injective; simp [← mul_assoc]

lemma prepend_comm (x y : M) (v : Wedge R n M) :
    prepend _ x (prepend n y v) = -prepend _ y (prepend n x v) := by
  rw [eq_neg_iff_add_eq_zero]; apply val_injective
  simp [← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap]

lemma map_zeroEquiv_symm (f : M →ₗ[R] N) (r : R) :
    map 0 f ((zeroEquiv R M).symm r) = (zeroEquiv R N).symm r := by
  simp [zeroEquiv_symm_apply]
  rw [Subsingleton.elim (⇑f ∘ Fin.elim0) Fin.elim0]

lemma map_oneEquiv_symm (f : M →ₗ[R] N) (x : M) :
    map 1 f ((oneEquiv R M).symm x) = (oneEquiv R N).symm (f x) := by
  simp only [oneEquiv_symm_apply, map_wedge]; rfl

lemma map_prepend (f : M →ₗ[R] N) (x : M) (v : Wedge R n M) :
    map _ f (prepend _ x v) = prepend n (f x) (map n f v) := by
  simp only [prepend, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← map_oneEquiv_symm]
  simp only [← mapₛₗ_eq_map, mapₛₗ_mul]

lemma val_zeroEquiv_symm (r : R) :
    val ((zeroEquiv R M).symm r) = algebraMap R _ r := by
  simp [zeroEquiv_symm_apply]
  rw [Algebra.smul_def, mul_one]

open CliffordAlgebra

lemma contractLeft_val_mem (η : M →ₗ[R] R) (v : Wedge R (n+1) M) :
    contractLeft η (val v) ∈ (LinearMap.range (val (n := n))) := by
  induction n with
  | zero =>
    obtain ⟨x,rfl⟩ := (oneEquiv R M).symm.surjective v
    refine ⟨(zeroEquiv R M).symm (η x), ?_⟩
    rw [val_zeroEquiv_symm, val_oneEquiv_symm]
    exact (contractLeft_ι ..).symm
  | succ n ih =>
    induction v using prepend_induction with
    | prep x v =>
      obtain ⟨w, hw⟩ := ih v
      refine ⟨η x • v - prepend _ x w, ?_⟩
      simp only [map_sub, map_smul, val_prepend, hw]
      exact (contractLeft_ι_mul ..).symm
    | add _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy

def contract (n : ℕ) :
    (M →ₗ[R] R) →ₗ[R] Wedge R (n+1) M →ₗ[R] Wedge R n M :=
  LinearMap.mk₂ R
    (fun η v ↦ ⟨contractLeft η (val v), by
      obtain ⟨w, hw⟩ := contractLeft_val_mem η v
      exact hw ▸ val_mem w⟩)
    (by intros; apply Subtype.ext; simp; rfl)
    (by intros; apply Subtype.ext; simp; rfl)
    (by intros; apply Subtype.ext; simp; rfl)
    (by intros; apply Subtype.ext; simp; rfl)

lemma val_contract (η : M →ₗ[R] R) (v : Wedge R (n+1) M) :
    val (contract n η v) = contractLeft η (val v) := rfl

lemma contract_one (η : M →ₗ[R] R) (x : M) :
    contract 0 η ((oneEquiv R M).symm x) = (zeroEquiv R M).symm (η x) := by
  apply val_injective
  rw [val_zeroEquiv_symm, val_contract, val_oneEquiv_symm]
  exact contractLeft_ι ..

lemma contract_prepend_zero (η : M →ₗ[R] R) (x : M) (v : Wedge R 0 M) :
    contract 0 η (prepend 0 x v) = η x • v := by
  apply (zeroEquiv R M).injective
  simp [prepend_zero, contract_one, mul_comm]

lemma contract_prepend (η : M →ₗ[R] R) (x : M) (v : Wedge R (n+1) M) :
    contract _ η (prepend _ x v) = η x • v - prepend n x (contract n η v) := by
  apply val_injective
  simp only [map_sub, map_smul, val_prepend, val_contract]
  exact contractLeft_ι_mul ..

lemma contract_sq (η : M →ₗ[R] R) (v : Wedge R (n+2) M) :
    contract n η (contract _ η v) = 0 := by
  apply val_injective
  rw [map_zero, val_contract, val_contract]
  exact contractLeft_contractLeft ..

lemma contract_comm (η μ : M →ₗ[R] R) (v : Wedge R (n+2) M) :
    contract n η (contract _ μ v) = -contract n μ (contract _ η v) := by
  apply val_injective
  simp only [map_neg, val_contract]
  exact contractLeft_comm ..

lemma contract_map (f : M →ₗ[R] N) (η : N →ₗ[R] R) (v : Wedge R (n+1) M) :
    contract n η (map _ f v) = map n f (contract n (η ∘ₗ f) v) := by
  induction n with
  | zero =>
    obtain ⟨x,rfl⟩ := (oneEquiv R M).symm.surjective v
    rw [map_oneEquiv_symm, contract_one, contract_one, map_zeroEquiv_symm]; rfl
  | succ n ih =>
    induction v using prepend_induction with
    | prep x v =>
      rw [map_prepend, contract_prepend, contract_prepend, map_sub, map_smul, map_prepend, ih]; rfl
    | add _ _ h k => simp [h,k]

/-- Rank-one perturbation identity. -/
lemma map_add_smulRight (f : M →ₗ[R] N) (η : M →ₗ[R] R) (y : N)
    (v : Wedge R (n+1) M) :
    map _ (f + η.smulRight y) v =
      map _ f v + prepend n y (map n f (contract n η v)) := by
  induction n with
  | zero =>
    obtain ⟨x,rfl⟩ := (oneEquiv R M).symm.surjective v
    simp [map_oneEquiv_symm, contract_one, map_zeroEquiv_symm, prepend_zero]
  | succ n ih =>
    induction v using prepend_induction with
    | prep x v =>
      simp only [map_prepend, ih, contract_prepend, LinearMap.add_apply, LinearMap.smulRight_apply,
        map_add, map_smul, LinearMap.smul_apply, map_sub, prepend_sq, smul_zero]
      rw [prepend_comm (f x) y]
      abel
    | add _ _ h k =>
      simp only [map_add,h,k]; abel

open Function

/-- The residue short exact sequence, with composite back to the wedge of
the larger module given by contraction. -/
theorem exists_residue {f : M →ₗ[R] N} {η : N →ₗ[R] R}
    (hf : Injective f) (he : Exact f η) (hη : Surjective η) (n : ℕ) :
    ∃ res : Wedge R (n+1) N →ₗ[R] Wedge R n M,
      Injective (map n f) ∧ Injective (map (n+1) f) ∧
      Exact (map _ f) res ∧ Surjective res ∧
      ∀ v, map n f (res v) = contract n η v := by
  obtain ⟨y, hy⟩ := hη 1
  obtain ⟨r, hr⟩ : ∃ r : N →ₗ[R] M, (f ∘ₗ r) + η.smulRight y = LinearMap.id := by
    let t := (LinearMap.id - η.smulRight y).codRestrict f.range (fun x ↦ (he _).mp (by simp [hy]))
    let e := LinearEquiv.ofInjective f hf
    refine ⟨e.symm.toLinearMap ∘ₗ t, (eq_sub_iff_add_eq.mp ?_)⟩
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply (t x))
  have hz : η ∘ₗ f = 0 := LinearMap.ext fun _ ↦ (he _).mpr ⟨_,rfl⟩
  have hrf : r ∘ₗ f = LinearMap.id := by
    ext x
    apply hf
    simpa [show η (f x) = 0 from LinearMap.congr_fun hz x] using LinearMap.congr_fun hr (f x)
  have li m : LeftInverse (map m r) (map m f) := by
    intro v; rw [← LinearMap.comp_apply, ← map_comp, hrf, map_id]; rfl
  have h1 {m} (v : Wedge R (m+1) M) :
      contract m η (map _ f v) = 0 := by rw [contract_map,hz]; simp
  have h2 {m} (v : Wedge R m M) :
      contract m η (prepend _ y (map _ f v)) = map _ f v := by
    cases m with
    | zero => simp [contract_prepend_zero,hy]
    | succ => simp [contract_prepend,h1,hy]
  let s := map n r ∘ₗ contract n η
  have h3 (v : Wedge R (n+1) N) :
      v = map _ f (map _ r v) + prepend _ y (map n f (s v)) := by
    simpa [hr,map_comp,s] using map_add_smulRight (f ∘ₗ r) η y v
  refine ⟨s,(li _).injective,(li _).injective,?_,?_,?_⟩
  · intro v
    constructor
    · intro h
      exact ⟨_, (by simpa [h] using (h3 v).symm)⟩
    · rintro ⟨w,rfl⟩
      simp [s,h1]
  · intro v
    exact ⟨prepend n y (map n f v), by rw [show s = _ from rfl, LinearMap.comp_apply, h2, li]⟩
  · intro v
    conv_rhs => rw [h3 v, map_add, h1, h2, zero_add]

/-! ## Contracting a Hom -/

variable {E : Type*} [AddCommGroup E] [Module R E]
  {ι : Type*} [Fintype ι]

lemma hom_eq_sum_smulRight (b : Basis ι R M) (g : M →ₗ[R] E) :
    g = ∑ i, (b.coord i).smulRight (g (b i)) := by
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul, ← map_sum]
  rw [show ∑ i, b.coord i x • b i = x from b.sum_repr x]

section
variable [Free R M] [Module.Finite R M]

/-- `Hom(M, Λ^(n+1) E) → Λ^n E`, for M finite free,
contracting by the map `f : E → M`. -/
def contractHom (n : ℕ) (f : E →ₗ[R] M) :
    (M →ₗ[R] Wedge R (n+1) E) →ₗ[R] Wedge R n E :=
  let b := Free.chooseBasis R M
  ∑ i, contract n (b.coord i ∘ₗ f) ∘ₗ LinearMap.applyₗ (b i)

lemma contractHom_smulRight (f : E →ₗ[R] M) (η : M →ₗ[R] R) (v : Wedge R (n+1) E) :
    contractHom n f (η.smulRight v) = contract n (η ∘ₗ f) v := by
  let b := Free.chooseBasis R M
  have : η ∘ₗ f = ∑ i, η (b i) • (b.coord i ∘ₗ f) := by
    ext x
    simpa [map_sum,mul_comm, -Basis.sum_repr] using congrArg η (b.sum_repr (f x)).symm
  simp [contractHom, LinearMap.sum_apply, this, b]

lemma contractHom_eq_sum (b : Basis ι R M) (f : E →ₗ[R] M) (g : M →ₗ[R] Wedge R (n+1) E) :
    contractHom n f g = ∑ i, contract n (b.coord i ∘ₗ f) (g (b i)) := by
  conv_lhs => rw [hom_eq_sum_smulRight b g]
  simp [contractHom_smulRight]

lemma map_contractHom (f : E →ₗ[R] N) (g : N →ₗ[R] M) (h : M →ₗ[R] Wedge R (n+1) E) :
    map n f (contractHom n (g ∘ₗ f) h) = contractHom n g (map _ f ∘ₗ h) := by
  simp [contractHom,contract_map,LinearMap.comp_assoc]

lemma contract_contractHom (η : E →ₗ[R] R) (f : E →ₗ[R] M) (h : M →ₗ[R] Wedge R (n+2) E) :
    contract n η (contractHom _ f h) = -contractHom n f (contract _ η ∘ₗ h) := by
  simp [contractHom,contract_comm η]

lemma contractHom_prepend_comp (x : E) (f : E →ₗ[R] M)
    (g : M →ₗ[R] Wedge R (n+1) E) :
    contractHom _ f (prepend _ x ∘ₗ g) =
      g (f x) - prepend _ x (contractHom n f g) := by
  simp only [contractHom, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    contract_prepend, Finset.sum_sub_distrib, ← map_smul, ← map_sum]
  simp

lemma contractHom_prepend (b : Basis ι R M) (v : Wedge R n M) :
    contractHom n LinearMap.id ((prepend n).flip v) =
      ((Fintype.card ι : R) - n) • v := by
  classical
  induction n with
  | zero =>
    simp [contractHom_eq_sum b, contract_prepend_zero, Nat.cast_smul_eq_nsmul]
  | succ n ih =>
    induction v using prepend_induction with
    | prep x v =>
      have : (prepend _).flip (prepend n x v) = -(prepend _ x ∘ₗ (prepend n).flip v) :=
        LinearMap.ext fun _ ↦ prepend_comm ..
      rw [this, map_neg, contractHom_prepend_comp, ih, map_smul, LinearMap.flip_apply, LinearMap.id_apply,
        neg_sub, Nat.cast_succ, ← sub_sub, sub_smul (_ - _), one_smul]
    | add _ _ hx hy => simp [hx,hy]

end
end OAI.NumberTheory.Transcendence.Wedge
