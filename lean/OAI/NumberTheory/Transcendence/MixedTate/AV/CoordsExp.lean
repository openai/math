module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Coords
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lattice
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Coordinate exponential formulas
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G : AGp S} {s : S.pt ℂ} {ι : Type} [ExpTheory]

namespace VectorCoords
variable (c : G.VectorCoords ι)

@[simp] lemma val_exp (v : G.Lie s) (i : ι) :
    c.val (G.exp s v) i = c.lie s v i := by
  let f (z : ℂ) := c.val (G.exp s (z • v)) i
  have hf (z w : ℂ) : f (z + w) = f z + f w := by simp [f, add_smul]
  have h₀ : HasDerivAt f (c.lie s v i) 0 := by
    simpa only [eval_raw, lie_apply] using! (exp_isExp G s v).deriv _ (c.regAt_raw i _)
  have h₁ (z : ℂ) : HasDerivAt f (c.lie s v i) z := by
    rw [← sub_self z] at h₀
    simpa [Function.comp_def, ← hf] using
      (h₀.comp (h := fun y => y - z) z ((hasDerivAt_id z).sub_const z)).add_const (f z)
  have h₂ (z : ℂ) : HasDerivAt (fun w => f w - w * c.lie s v i) 0 z := by
    simpa using! (h₁ z).sub ((hasDerivAt_id' z).mul_const (c.lie s v i))
  simpa [f, sub_eq_zero] using is_const_of_deriv_eq_zero (fun z => (h₂ z).differentiableAt)
    (fun z => (h₂ z).deriv) 1 0

lemma pt_exp (v : G.Lie s) : c.pt s (G.exp s v) = c.lie s v :=
  funext (c.val_exp v)

include c in
lemma exp_bijective (s : S.pt ℂ) : Function.Bijective (G.exp s) := by
  have : (G.exp s : _ → _) = ((c.lie s).toEquiv.trans (c.pt s).symm.toEquiv : _ → _) :=
    funext fun v => ((c.pt s).eq_symm_apply).mpr (c.pt_exp v)
  rw [this]
  exact Equiv.bijective _

end VectorCoords

lemma IsVector.exp_bijective (h : G.IsVector) (s : S.pt ℂ) :
    Function.Bijective (G.exp s) := by
  obtain ⟨_,_,⟨c⟩⟩ := h; exact c.exp_bijective s

lemma IsVector.lattice_eq (h : G.IsVector) (s : S.pt ℂ) : G.lattice s = ⊥ := by
  ext
  exact map_eq_zero_iff _ (h.exp_bijective s).injective

lemma IsVector.latticeQ_eq (h : G.IsVector) (s : S.pt ℂ) : G.latticeQ s = ⊥ := by
  simp [latticeQ, h.lattice_eq]

namespace TorusCoords
variable (c : G.TorusCoords ι)

@[simp] lemma val_exp (v : G.Lie s) (i : ι) :
    c.val (G.exp s v) i = Complex.exp (c.lie s v i) := by
  let f (z : ℂ) := c.val (G.exp s (z • v)) i
  let a := c.lie s v i
  have hf (z w : ℂ) : f (z + w) = f z * f w := by simp [f, add_smul]
  have h₀ : HasDerivAt f a 0 := by
    simpa only [eval_raw, a, lie_apply] using! (exp_isExp G s v).deriv _ (c.regAt_raw i _)
  have h₁ (z : ℂ) : HasDerivAt f (a * f z) z := by
    rw [← sub_self z] at h₀
    simpa [Function.comp_def, ← hf] using
      (h₀.comp (h := fun y => y - z) z ((hasDerivAt_id z).sub_const z)).mul_const (f z)
  have h₂ (z : ℂ) : HasDerivAt (fun w => f w / Complex.exp (w * a)) 0 z := by
    convert! (h₁ z).div ((hasDerivAt_id' z).mul_const a).cexp (Complex.exp_ne_zero _)
      using 1
    ring
  simpa [f, a, div_eq_one_iff_eq (Complex.exp_ne_zero _)] using
    is_const_of_deriv_eq_zero (fun z => (h₂ z).differentiableAt) (fun z => (h₂ z).deriv) 1 0

include c in
lemma exp_surjective (s : S.pt ℂ) : Function.Surjective (G.exp s) := by
  intro g
  refine ⟨(c.lie s).symm (fun i => Complex.log (c.val g i)), c.ext_pt fun i => ?_⟩
  rw [val_exp, LinearEquiv.apply_symm_apply, Complex.exp_log (c.val_unit _ i).ne_zero]

lemma mem_lattice (v : G.Lie s) :
    v ∈ G.lattice s ↔ ∀ i, ∃ n : ℤ, c.lie s v i = (n : ℂ) * tatePeriod := by
  rw [AGp.mem_lattice]
  simp only [tatePeriod, ← Complex.exp_eq_one_iff, ← val_exp]
  exact ⟨fun h => by rw [h]; exact c.val_zero, fun h => c.ext_pt fun i => by rw [h, val_zero]⟩

def lattice (s : S.pt ℂ) : (ι → ℤ) ≃ₗ[ℤ] G.lattice s := by
  let f (n : ι → ℤ) := (c.lie s).symm fun i => (n i : ℂ) * tatePeriod
  have hf (n) : f n ∈ G.lattice s :=
    (c.mem_lattice _).mpr (fun i => ⟨n i, by simp [f]⟩)
  let g : (ι → ℤ) →ₗ[ℤ] G.lattice s :=
    (AddMonoidHom.mk' (fun n => (⟨f n,hf n⟩ : G.lattice s)) (by
      intros; apply Subtype.ext; apply (c.lie s).injective; ext1; simp [f, add_mul])).toIntLinearMap
  exact LinearEquiv.ofBijective g ⟨by
    intro a b e
    have h : f a = f b := congrArg Subtype.val e
    funext i
    simpa [f] using congrFun (congrArg (c.lie s) h) i, by
    intro v
    choose n hn using (c.mem_lattice _).mp v.property
    exact ⟨n, Subtype.ext ((c.lie s).symm_apply_eq.mpr (funext hn).symm)⟩⟩

lemma lattice_apply (n : ι → ℤ) :
    (c.lattice s n : G.Lie s) = (c.lie s).symm (fun i => (n i : ℂ) * tatePeriod) := rfl

@[simp] lemma lie_lattice (n : ι → ℤ) (i : ι) :
    c.lie s (c.lattice s n) i = (n i : ℂ) * tatePeriod := by rw [lattice_apply]; simp

include c in
lemma span_lattice [Finite ι] (s : S.pt ℂ) :
    Submodule.span ℂ (G.lattice s : Set (G.Lie s)) = ⊤ := by
  classical
  let := Fintype.ofFinite ι
  apply top_unique
  rw [← ((Pi.basisFun ℂ ι).map (c.lie s).symm).span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  apply (Submodule.smul_mem_iff _ tatePeriod_ne_zero).mp
  apply Submodule.subset_span
  exact (c.mem_lattice _).mpr fun j => ⟨if j = i then 1 else 0, by
    simp [Pi.single_apply]⟩

end TorusCoords

omit [ExpTheory] in
lemma baseChange_iff_bijective
    {R K M N : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Module K N]
    [IsScalarTower R K N] (f : M →ₗ[R] N) :
    IsBaseChange K f ↔ Function.Bijective (f.liftBaseChange K) := by
  constructor
  · intro h
    have e : ⇑(f.liftBaseChange K) = h.equiv := by
      funext x
      induction x with
      | tmul => rw [LinearMap.liftBaseChange_tmul, h.equiv_tmul]
      | add _ _ i j => rw [map_add, map_add, i, j]
    rw [e]; exact h.equiv.bijective
  · intro h
    apply IsBaseChange.of_equiv (LinearEquiv.ofBijective _ h)
    intro x
    rw [LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul, one_smul]

omit [ExpTheory] in
lemma baseChange_iff_finrank_span
    {R K M N : Type*} [CommRing R] [Nontrivial R] [Field K] [Algebra R K]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module K N]
    [IsScalarTower R K N] [Module.Finite R M] [Module.Free R M] [Module.Finite K N]
    (f : M →ₗ[R] N) :
    IsBaseChange K f ↔ Module.finrank K N = Module.finrank R M ∧
      Submodule.span K (Set.range f) = ⊤ := by
  have e : (f.liftBaseChange K).range = Submodule.span K (Set.range f) :=
    f.range_liftBaseChange K
  rw [← e, LinearMap.range_eq_top]
  constructor
  · intro h
    exact ⟨h.equiv.symm.finrank_eq.trans (Module.finrank_baseChange (M' := M) (S := R) (R := K)),
      ((baseChange_iff_bijective f).mp h).2⟩
  · rintro ⟨h₁,h₂⟩
    rw [baseChange_iff_bijective]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.liftBaseChange K)
      ((Module.finrank_baseChange (M' := M) (S := R) (R := K)).trans h₁.symm)).mpr h₂, h₂⟩

/-- A perfect period comparison: the lattice base-changes to all of Lie. -/
def Balanced (G : AGp S) (s : S.pt ℂ) : Prop :=
  IsBaseChange ℂ (G.lattice s).subtype

lemma balanced_iff : G.Balanced s ↔
    Module.finrank ℂ (G.Lie s) = Module.finrank ℤ (G.lattice s) ∧
    Submodule.span ℂ (G.lattice s : Set (G.Lie s)) = ⊤ := by
  rw [Balanced, baseChange_iff_finrank_span, ← LinearMap.coe_range, Submodule.range_subtype]

lemma balanced_iff_latticeQ : G.Balanced s ↔ IsBaseChange ℂ (G.latticeQ s).subtype := by
  rw [balanced_iff, baseChange_iff_finrank_span, ← LinearMap.coe_range, Submodule.range_subtype,
    finrank_latticeQ, latticeQ, Submodule.span_span_of_tower]

lemma Balanced.isBaseChangeQ (h : G.Balanced s) : IsBaseChange ℂ (G.latticeQ s).subtype :=
  balanced_iff_latticeQ.mp h

lemma Balanced.finrank (h : G.Balanced s) :
    Module.finrank ℂ (G.Lie s) = Module.finrank ℤ (G.lattice s) :=
  (balanced_iff.mp h).1

lemma Balanced.span (h : G.Balanced s) :
    Submodule.span ℂ (G.lattice s : Set (G.Lie s)) = ⊤ :=
  (balanced_iff.mp h).2

lemma IsTorus.exp_surjective (h : G.IsTorus) (s : S.pt ℂ) : Function.Surjective (G.exp s) := by
  obtain ⟨_,_,⟨c⟩⟩ := h; exact c.exp_surjective s

lemma IsTorus.balanced (h : G.IsTorus) (s : S.pt ℂ) : G.Balanced s := by
  obtain ⟨ι,h,⟨c⟩⟩ := h
  let := Fintype.ofFinite ι
  rw [balanced_iff, c.finrank, ← (c.lattice s).finrank_eq]
  exact ⟨by simp,c.span_lattice s⟩


lemma Cart.balanced_iff {T : Scheme.{0}} {G' : AGp T} {u : S ⟶ T} {t : T.pt ℂ}
    (a : Cart u G G') (e : u.pt s = t) :
    G.Balanced s ↔ G'.Balanced t := by
  rw [AGp.balanced_iff, AGp.balanced_iff, (a.d e).finrank_eq, (a.dZ e).finrank_eq]
  apply and_congr_right; intro _
  have eq : (a.d e).toLinearMap '' (G.lattice s : Set (G.Lie s)) = G'.lattice t := by
    ext v; obtain ⟨v,rfl⟩ := (a.d e).surjective v
    simp
  rw [← eq, ← Submodule.map_span, Submodule.map_eq_top_iff]

end OAI.NumberTheory.Transcendence.AGp
