module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Basic.Real.Basic

namespace OAI

/-! Brauer–Nesbitt argument over the reals.
Finite-dimensional orthogonal representations are determined by their character. -/

namespace Yamabe.Index.Character

open Module (End finrank)
open Function

universe u

section Alg

variable (A : Type*) [Ring A] [Algebra ℝ A]
variable (M N : Type u) [AddCommGroup M] [Module ℝ M] [Module A M] [IsScalarTower ℝ A M]
  [AddCommGroup N] [Module ℝ N] [Module A N] [IsScalarTower ℝ A N]

private noncomputable def χ : A →ₗ[ℝ] ℝ :=
  LinearMap.trace ℝ M ∘ₗ (Algebra.lsmul ℝ ℝ M).toLinearMap

variable {A M N}

private lemma χ_congr (e : M ≃ₗ[A] N) : χ A M = χ A N := by
  ext a
  change LinearMap.trace ℝ M (Algebra.lsmul ℝ ℝ M a) =
    LinearMap.trace ℝ N (Algebra.lsmul ℝ ℝ N a)
  rw [← LinearMap.trace_conj' _ (e.restrictScalars ℝ)]
  congr 1
  ext x
  change e (a • e.symm x) = a • x
  rw [map_smul, e.apply_symm_apply]

variable (A M N) [Module.Finite ℝ M] [Module.Finite ℝ N]

private lemma χ_one : χ A M 1 = finrank ℝ M := by
  change LinearMap.trace ℝ M (Algebra.lsmul ℝ ℝ M (1 : A)) = _
  rw [map_one, LinearMap.trace_one]

private lemma χ_prod : χ A (M × N) = χ A M + χ A N := by
  ext a
  exact LinearMap.trace_prodMap' (Algebra.lsmul ℝ ℝ M a) (Algebra.lsmul ℝ ℝ N a)

variable [IsSemisimpleModule A M] [IsSemisimpleModule A N]

omit [Algebra ℝ A] [Module ℝ M] [IsScalarTower ℝ A M] [Module ℝ N] [IsScalarTower ℝ A N]
    [Module.Finite ℝ M] [Module.Finite ℝ N] in
private lemma prod_ss : IsSemisimpleModule A (M × N) := by
  rw [← Submodule.topEquiv.isSemisimpleModule_iff_of_bijective
    (LinearEquiv.bijective _), ← LinearMap.sup_range_inl_inr]
  exact .sup (.range _) (.range _)

private lemma double_centralizer (f : End (End A (M × N)) (M × N)) :
    ∃ a : A, ∀ v : M × N, a • v = f v := by
  have : Module.Finite (End A (M × N)) (M × N) := .of_restrictScalars_finite ℝ _ _
  have := prod_ss A M N
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective f
  exact ⟨a, fun v => LinearMap.congr_fun ha v⟩

private lemma nonzero_or (pos : 0 < finrank ℝ M) (h : χ A M = χ A N) :
    (∃ f : M →ₗ[A] N, f ≠ 0) ∨ (∃ f : N →ₗ[A] M, f ≠ 0) := by
  by_contra! hn
  -- projection onto M commutes with all module endomorphisms
  let p : End (End A (M × N)) (M × N) :=
    { toFun := fun v => (v.1, 0)
      map_add' := by simp
      map_smul' := by
        rintro f ⟨x,y⟩
        have h₁ : (f (x,0)).2 = 0 := LinearMap.congr_fun
          (hn.1 (LinearMap.snd A M N ∘ₗ f ∘ₗ LinearMap.inl A M N)) x
        have h₂ : (f (0,y)).1 = 0 := LinearMap.congr_fun
          (hn.2 (LinearMap.fst A M N ∘ₗ f ∘ₗ LinearMap.inr A M N)) y
        change ((f (x,y)).1, 0) = f (x,0)
        rw [show (x,y) = (x,0) + (0,y) by simp, map_add, Prod.fst_add, h₂, add_zero]
        exact Prod.ext rfl h₁.symm }
  obtain ⟨a, ha⟩ := double_centralizer A M N p
  have hm : Algebra.lsmul ℝ ℝ M a = 1 :=
    LinearMap.ext fun x => congrArg Prod.fst (ha (x,0))
  have hn' : Algebra.lsmul ℝ ℝ N a = 0 :=
    LinearMap.ext fun y => congrArg Prod.snd (ha (0,y))
  have ht := LinearMap.congr_fun h a
  change LinearMap.trace ℝ M (Algebra.lsmul ℝ ℝ M a) =
    LinearMap.trace ℝ N (Algebra.lsmul ℝ ℝ N a) at ht
  rw [hm, hn', map_zero, LinearMap.trace_one, Nat.cast_eq_zero] at ht
  exact pos.ne' ht

private lemma nonzero (pos : 0 < finrank ℝ M) (h : χ A M = χ A N) :
    ∃ f : M →ₗ[A] N, f ≠ 0 := by
  rcases nonzero_or A M N pos h with h|⟨g,hg⟩
  · exact h
  obtain ⟨f₀,hf₀⟩ := IsSemisimpleModule.lifting_property g.rangeRestrict
    g.surjective_rangeRestrict (LinearMap.id : End A (LinearMap.range g))
  obtain ⟨f,hf⟩ := IsSemisimpleModule.extension_property (LinearMap.range g).subtype
    (Submodule.subtype_injective _) f₀
  refine ⟨f, ?_⟩
  rintro rfl
  apply hg
  rw [← hf, LinearMap.zero_comp, LinearMap.comp_zero] at hf₀
  ext x
  exact congrArg Subtype.val (LinearMap.congr_fun hf₀.symm (g.rangeRestrict x))

omit [Algebra ℝ A] [Module ℝ M] [IsScalarTower ℝ A M] [Module ℝ N] [IsScalarTower ℝ A N]
    [Module.Finite ℝ M] [Module.Finite ℝ N] [IsSemisimpleModule A N] in
private lemma split (f : M →ₗ[A] N) :
    Nonempty ((LinearMap.ker f × LinearMap.range f) ≃ₗ[A] M) := by
  obtain ⟨L,hL⟩ := exists_isCompl (LinearMap.ker f)
  exact ⟨(.trans (.prodCongr (.refl ..)
    (f.quotKerEquivRange.symm.trans (Submodule.quotientEquivOfIsCompl _ _ hL)))
    (Submodule.prodEquivOfIsCompl _ _ hL))⟩

private lemma iso (h : χ A M = χ A N) : Nonempty (M ≃ₗ[A] N) := by
  induction hn : finrank ℝ M using Nat.strong_induction_on generalizing M N with
  | h n ih =>
  rcases Nat.eq_zero_or_pos (finrank ℝ M) with hz | pos
  · have hdim := LinearMap.congr_fun h 1
    rw [χ_one, χ_one, Nat.cast_inj, hz] at hdim
    have : Subsingleton M := Module.finrank_zero_iff.mp hz
    have : Subsingleton N := Module.finrank_zero_iff.mp hdim.symm
    exact ⟨.ofSubsingleton ..⟩
  obtain ⟨f,hf⟩ := nonzero A M N pos h
  obtain ⟨e⟩ := split A M N f
  obtain ⟨L,hL⟩ := exists_isCompl (LinearMap.range f)
  let e' := Submodule.prodEquivOfIsCompl _ _ hL.symm
  have : Module.Finite ℝ (LinearMap.range f) :=
    inferInstanceAs (Module.Finite ℝ ((LinearMap.range f).restrictScalars ℝ))
  have : Module.Finite ℝ (LinearMap.ker f) :=
    inferInstanceAs (Module.Finite ℝ ((LinearMap.ker f).restrictScalars ℝ))
  have : Module.Finite ℝ L := inferInstanceAs (Module.Finite ℝ (L.restrictScalars ℝ))
  rw [← χ_congr e, ← χ_congr e', χ_prod, χ_prod, add_left_inj] at h
  have lt : finrank ℝ (LinearMap.ker f) < n := by
    rw [← hn, ← (e.restrictScalars ℝ).finrank_eq, Module.finrank_prod]
    have : Nontrivial (LinearMap.range f) :=
      Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hf)
    exact Nat.lt_add_of_pos_right Module.finrank_pos
  obtain ⟨g⟩ := ih _ lt _ _ h rfl
  exact ⟨e.symm.trans ((g.prodCongr (.refl ..)).trans e')⟩

end Alg

open scoped MonoidAlgebra
variable {G : Type*} [Group G]
variable {M N : Type u} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
  [AddCommGroup N] [Module ℝ N] [Module.Finite ℝ N]
variable (ρ : Representation ℝ G M) (σ : Representation ℝ G N)

public lemma orthogonal (B : LinearMap.BilinForm ℝ M)
    (sym : ∀ x y, B x y = B y x) (pos : ∀ x, B x x = 0 → x = 0)
    (inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    Representation.IsSemisimpleRepresentation ρ := by
  constructor
  intro S
  have hB : B.IsRefl := fun x y h => (sym y x).trans h
  have hc : IsCompl S.toSubmodule (B.orthogonal S.toSubmodule) := by
    rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hB, Submodule.disjoint_def]
    exact fun x hx hb => pos x (LinearMap.BilinForm.mem_orthogonal_iff.mp hb x hx)
  refine ⟨⟨B.orthogonal S.toSubmodule, ?_⟩, IsCompl.of_eq
    (Subrepresentation.toSubmodule_injective hc.inf_eq_bot)
    (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩
  intro g x hx
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
  intro y hy
  rw [← inv g⁻¹, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  exact hx _ (S.apply_mem_toSubmodule _ hy)

omit [Module.Finite ℝ M] in
private lemma χ_of (g : G) : χ ℝ[G] ρ.asModule (MonoidAlgebra.of ℝ G g) =
    LinearMap.trace ℝ M (ρ g) := by
  rw [← LinearMap.trace_conj' (ρ g) ρ.asModuleEquiv.symm]
  change LinearMap.trace ℝ _ (Algebra.lsmul ℝ ℝ ρ.asModule _) = _
  congr 1
  ext x
  change _ = ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv x))
  rw [ρ.asModuleEquiv_symm_map_rho, ρ.asModuleEquiv.symm_apply_apply]
  rfl

/-- Equality of characters detects isomorphism. -/
public theorem detect (hρ : Representation.IsSemisimpleRepresentation ρ)
    (hσ : Representation.IsSemisimpleRepresentation σ)
    (trace : ∀ g, LinearMap.trace ℝ _ (ρ g) = LinearMap.trace ℝ _ (σ g)) :
    ∃ e : M ≃ₗ[ℝ] N, ∀ g x, e (ρ g x) = σ g (e x) := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hρ hσ
  have h : χ ℝ[G] ρ.asModule = χ ℝ[G] σ.asModule := by
    apply LinearMap.ext
    intro z
    induction z using MonoidAlgebra.induction_on with
    | of g => rw [χ_of, χ_of, trace]
    | add _ _ h h' => rw [map_add, map_add, h, h']
    | smul _ _ h => rw [map_smul, map_smul, h]
  obtain ⟨e⟩ := iso _ _ _ h
  refine ⟨ρ.asModuleEquiv.symm.trans ((e.restrictScalars ℝ).trans σ.asModuleEquiv),
    fun g x => ?_⟩
  change σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ g x))) =
    σ g (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm x)))
  apply σ.asModuleEquiv.symm.injective
  rw [ρ.asModuleEquiv_symm_map_rho, σ.asModuleEquiv_symm_map_rho,
    σ.asModuleEquiv.symm_apply_apply, σ.asModuleEquiv.symm_apply_apply, map_smul]

omit [Module.Finite ℝ M] [Module.Finite ℝ N] in
public lemma product (hρ : Representation.IsSemisimpleRepresentation ρ)
    (hσ : Representation.IsSemisimpleRepresentation σ) :
    Representation.IsSemisimpleRepresentation (ρ.prod σ) := by
  let τ := ρ.prod σ
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hρ hσ ⊢
  have := prod_ss ℝ[G] ρ.asModule σ.asModule
  let e := τ.asModuleEquiv.trans (.prodCongr ρ.asModuleEquiv.symm σ.asModuleEquiv.symm)
  apply IsSemisimpleModule.congr (M := ρ.asModule × σ.asModule)
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro z x
  change e (z • x) = z • e x
  induction z using MonoidAlgebra.induction_on with
  | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
  | smul c z h => rw [smul_assoc, map_smul, h, smul_assoc]
  | of g =>
    obtain ⟨⟨u,v⟩,rfl⟩ := τ.asModuleEquiv.symm.surjective x
    rw [← τ.asModuleEquiv_symm_map_rho]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact Prod.ext (ρ.asModuleEquiv_symm_map_rho g u) (σ.asModuleEquiv_symm_map_rho g v)

end Yamabe.Index.Character

end OAI
