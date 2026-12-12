module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSolverDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsCategory
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJBaseChange

/-!
# Coordinates for a realization

Integral basis consequences. For P1 §H-AJ.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Matrix Function Groups

namespace Coords

variable {K : IntermediateField ℚ ℂ} {B : Space (GK K)}
variable {b : Type} [DecidableEq b] [Fintype b] {Y : Sys K b}
variable (c : Coords B Y) (p : Nat.Primes)
open Arith.Local

/-- Column in Betti coordinates. -/
def aCol (x : B.arch.M) : Matrix b Unit ℂ :=
  of fun i _ => c.arch (B.arch.j x) i

/-- Column in étale coordinates. -/
def eCol : (B.et p).Λ →ₛₗ[stdEmbInt p.val] Matrix b Unit ℂ where
  toFun x := of fun i _ => stdEmb p.val (c.et p ((B.et p).toQ x) i)
  map_add' := by intros; ext; simp
  map_smul' a x := by
    ext
    rw [of_apply, map_smul, ← IsScalarTower.algebraMap_smul ℚ_[p] a, map_smul,
      Pi.smul_apply, smul_eq_mul, map_mul]
    rfl

lemma eCol_apply (x i j) :
    c.eCol p x i j = stdEmb p.val (c.et p ((B.et p).toQ x) i) := rfl

lemma eCol_inj : Injective (c.eCol p) := fun _ _ h =>
  (B.et p).toQ_injective <| (c.et p).injective <| funext fun i =>
    (stdEmb p.val).injective <| congrFun (congrFun h i) ()

lemma eCol_toEt (x) : c.eCol p ((B.et p).q (B.toEt p x)) = c.aCol x := by
  ext i j
  simp [eCol_apply, EtSpace.toQ_q, c.et_j, aCol, c.arch_j]

lemma eCol_act (h : Y.Etale) (σ x) :
    c.eCol p ((B.et p).ρΛ σ x) = (Y.rho p σ).val * c.eCol p x := by
  ext i j
  rw [eCol_apply, EtSpace.toQ_comm, c.et_act, ← h.map_val_rhoAdic]
  simp [mulVec, mul_apply, eCol_apply, dotProduct]

lemma aCol_over (x) : Over ⊥ (c.aCol x) :=
  fun i j => by rw [aCol, of_apply, c.arch_j]; exact intCast_mem _ _

lemma aCol_range (f : Matrix b Unit ℂ) (h : Over ⊥ f) : ∃ x, c.aCol x = f := by
  choose t ht using fun i => Subring.mem_bot.mp (h i ())
  obtain ⟨x,rfl⟩ := c.surj t
  exact ⟨x, Matrix.ext fun i _ => (c.arch_j _ i).trans (ht _)⟩

lemma eCol_over (x) : Over (Zp p) (c.eCol p x) := by
  obtain ⟨x,rfl⟩ := (B.et p).q_surjective x
  have xm : x ∈ _ := c.span p ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℤ_[p] _))
  induction xm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x,rfl⟩ := hx
    rw [eCol_toEt]
    exact (c.aCol_over _).mono bot_le
  | zero => rw [map_zero, map_zero]; exact Over.zero
  | add _ _ _ _ h h' => rw [map_add, map_add]; exact h.add h'
  | smul r x _ h =>
    rw [map_smul, map_smulₛₗ]
    exact fun i j => mul_mem (show stdEmbInt p.val r ∈ Zp p from ⟨r,rfl⟩) (h i j)

def basisLift (i : b) : B.arch.M := (c.surj (Pi.single i 1)).choose

lemma basisLift_val (i j) : c.arch (B.arch.j (c.basisLift i)) j = if j = i then 1 else 0 := by
  rw [basisLift, c.arch_j, (c.surj _).choose_spec]
  simp [Pi.single_apply]

lemma eCol_range (f : Matrix b Unit ℂ) (h : Over (Zp p) f) :
    ∃ t : b → ℤ_[p],
      c.eCol p (∑ i, t i • (B.et p).q (B.toEt p (c.basisLift i))) = f := by
  choose t ht using fun i => h i ()
  refine ⟨t, ?_⟩
  ext j u
  cases u
  simp [map_sum, map_smulₛₗ, eCol_toEt, Matrix.sum_apply, aCol, basisLift_val, ht]

lemma eCol_exists_iff (P : Matrix b Unit ℂ → Prop) :
    (∃ f : Matrix b Unit ℤ_[p], P (f.map (stdEmbInt p.val))) ↔ ∃ x, P (c.eCol p x) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨_,e⟩ := c.eCol_range p (f.map (stdEmbInt p.val)) fun i j => ⟨_,rfl⟩
    exact ⟨_,e ▸ hf⟩
  · rintro ⟨x,hx⟩
    choose f hf using fun i j => c.eCol_over p x i j
    exact ⟨of f, (Matrix.ext hf : (of f).map (stdEmbInt p.val) = _) ▸ hx⟩

lemma mul_aCol_basis {v : Type} (M : Matrix v b ℂ) (i j) :
    (M * c.aCol (c.basisLift j)) i () = M i j := by
  simp [mul_apply, aCol, basisLift_val]

include c in
lemma zFrame (h : Y.Etale) : Y.ZFrame := by
  refine (zFrame_iff h).mpr fun p σ i j => ?_
  rw [← c.mul_aCol_basis (Y.rho p σ).val i j, ← c.eCol_toEt p, ← c.eCol_act p h]
  exact c.eCol_over ..

include c in
lemma finite : Module.Finite ℤ_[p] (B.et p).Λ := by
  classical
  refine ⟨⟨Finset.univ.image fun i => (B.et p).q (B.toEt p (c.basisLift i)),
    top_unique fun x _ => ?_⟩⟩
  obtain ⟨t,e⟩ := c.eCol_range p _ (c.eCol_over p x)
  rw [← c.eCol_inj p e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span <| Finset.mem_image_of_mem _ (Finset.mem_univ i))

include c in
lemma good (h : Y.Etale) : (B.et p).Good := by
  have cont (x) : Continuous (fun σ => c.et p ((B.et p).ρQ σ x)) := by
    simp only [c.et_act]
    exact (Units.continuous_val.comp (h.continuous_rhoAdic p)).matrix_mulVec continuous_const
  have := c.finite p
  refine ⟨this, fun x => ?_, fun x => ?_⟩
  · let M := (B.et p).Λ
    let := moduleTopology ℤ_[p] M
    have := ModuleTopology.continuousAdd ℤ_[p] M
    have : CompactSpace M := by
      obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' ℤ_[p] M
      exact hf.compactSpace (IsModuleTopology.continuous_of_linearMap f)
    apply (IsModuleTopology.continuous_of_linearMap
      (((c.et p).toLinearMap.restrictScalars ℤ_[p]).comp (B.et p).toQ)).isClosedEmbedding
      ((c.et p).injective.comp (B.et p).toQ_injective) |>.isInducing.continuous_iff.mpr
    simpa [Function.comp_def, EtSpace.toQ_comm] using cont ((B.et p).toQ x)
  · simpa using (MContinuous.iff.mpr (cont x)).map (c.et p).symm.toLinearMap

variable {V : Space (GK K)} {v : Type} [DecidableEq v] [Fintype v]
  {Z : Sys K v} (d : Coords V Z) (i : B.Map V)

/-- Matrix of a map. -/
def mat : Matrix v b ℂ :=
  LinearMap.toMatrix' (d.arch.toLinearMap ∘ₗ i.d ∘ₗ c.arch.symm.toLinearMap)

lemma mat_arch (x) : c.mat d i *ᵥ c.arch x = d.arch (i.d x) := by
  simp [mat, LinearMap.toMatrix'_mulVec]

lemma mat_aCol (x) : c.mat d i * c.aCol x = d.aCol (i.m x) := by
  ext t j
  change (_ *ᵥ c.arch _) t = d.arch _ t
  rw [mat_arch, i.d_j]

lemma mat_rational : IsRationalPoint ℚ (c.mat d i) := by
  apply Over.rational
  intro k j
  rw [← c.mul_aCol_basis (c.mat d i), mat_aCol]
  exact d.aCol_over ..

lemma mat_inj : Injective (c.mat d i).mulVec := by
  intro x y e
  obtain ⟨x,rfl⟩ := c.arch.surjective x
  obtain ⟨y,rfl⟩ := c.arch.surjective y
  rw [mat_arch, mat_arch] at e
  exact congrArg _ (i.d_inj (d.arch.injective e))

lemma mat_eCol (x) :
    c.mat d i * c.eCol p ((B.et p).q x) = d.eCol p ((V.et p).q (i.e p x)) := by
  have xm : x ∈ _ := c.span p ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℤ_[p] _))
  induction xm using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x,rfl⟩ := hx
    rw [i.e_toEt, eCol_toEt, eCol_toEt, mat_aCol]
  | zero => simp
  | add _ _ _ _ h h' => simp only [map_add, Matrix.mul_add, h, h']
  | smul _ _ _ h => simp only [map_smul, map_smulₛₗ, Matrix.mul_smul, h]

lemma mat_comm (hy : Y.Etale) (hz : Z.Etale) (σ) :
    c.mat d i * (Y.rho p σ).val = (Z.rho p σ).val * c.mat d i := by
  ext k j
  rw [← c.mul_aCol_basis (_ * (Y.rho p σ).val),
      ← c.mul_aCol_basis ((Z.rho p σ).val * _),
      Matrix.mul_assoc, Matrix.mul_assoc, ← c.eCol_toEt p,
      mat_eCol, ← eCol_act _ _ hy, ← eCol_act _ _ hz,
      EtSpace.ρΛ_q, EtSpace.ρΛ_q, mat_eCol, i.e_comm]

end Coords

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
