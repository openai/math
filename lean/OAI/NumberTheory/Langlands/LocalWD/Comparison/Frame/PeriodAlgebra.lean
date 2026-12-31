module

public import OAI.NumberTheory.Langlands.WD.Morphism
public import OAI.NumberTheory.Langlands.LocalWD.FrameOps
public import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
public import Mathlib.RingTheory.FiniteType

/-!
# Period matrix algebra is finite type
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Comparison.Frame


open Module
open scoped Kronecker Matrix

variable {k Γ W S : Type} [Field k] [CharZero k] [Group Γ] [Group W]
  [TopologicalSpace W] [WeilDegree W] [CommRing S] [Algebra k S]
  {C : Comparison k Γ W S}
  {X X' : FRep k Γ} {D D' : WD k W}
  (F : C.Frame X D) (F' : C.Frame X' D')

def forward : Matrix F.m F.n C.L := F.Y.map C.eps

def backward : Matrix F.n F.m C.L := F.inv.inv.map C.eps

theorem forward_backward : F.forward * F.backward = 1 := by
  rw [forward, backward, ← Matrix.map_mul, F.inv.mul_inv, map_one_mat]

theorem backward_forward : F.backward * F.forward = 1 := by
  rw [forward, backward, ← Matrix.map_mul, F.inv.inv_mul, map_one_mat]

theorem backward_eq {B : Matrix F.n F.m C.L} (h : F.forward * B = 1) : F.backward = B :=
  calc
    _ = F.backward * (F.forward * B) := by rw [h, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, backward_forward, Matrix.one_mul]

theorem natural_forward (f : X.Hom X') :
    mat C.L F.b F'.b f.toLinearMap * F.forward =
      F'.forward * mat C.L F.c F'.c (F.map F' f).toLinearMap :=
  (F.natural F'.toWeilFrame f).symm

theorem natural_backward (f : X.Hom X') :
    F'.backward * mat C.L F.b F'.b f.toLinearMap =
      mat C.L F.c F'.c (F.map F' f).toLinearMap * F.backward := by
  calc
    _ = F'.backward * ((mat C.L F.b F'.b f.toLinearMap * F.forward) * F.backward) := by
      rw [Matrix.mul_assoc, forward_backward, Matrix.mul_one]
    _ = _ := by
      rw [natural_forward, Matrix.mul_assoc, ← Matrix.mul_assoc,
        backward_forward, Matrix.one_mul]

theorem map_injective (f : X.Hom X') (hf : Function.Injective f) :
    Function.Injective (F.map F' f).toLinearMap := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hr : finrank k (LinearMap.range (F.map F' f).toLinearMap) = finrank k D :=
    (F.wmap_rank F'.toWeilFrame f).trans ((LinearMap.finrank_range_of_inj hf).trans F.dim.symm)
  have e := LinearMap.finrank_range_add_finrank_ker (F.map F' f).toLinearMap
  omega

variable {F F'}
section
omit [CharZero k] [Group Γ] [Group W] [TopologicalSpace W] [WeilDegree W]
variable {i j l : Type}

def Inside (R : Subalgebra k C.L) (A : Matrix i j C.L) : Prop :=
  ∀ x y, A x y ∈ R

variable {R : Subalgebra k C.L} {A B : Matrix i j C.L}

theorem Inside.add (h : Inside R A) (h' : Inside R B) : Inside R (A+B) :=
  fun _ _ => R.add_mem (h _ _) (h' _ _)

theorem Inside.mul [Fintype j] {M : Matrix j l C.L} (h : Inside R A) (h' : Inside R M) :
    Inside R (A * M) :=
  fun _ _ => R.sum_mem fun _ _ => R.mul_mem (h _ _) (h' _ _)

theorem inside_mat {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module k U] [Module k V]
    [Fintype i] [DecidableEq i] [Fintype j]
    (b : Basis i k U) (c : Basis j k V) (f : U →ₗ[k] V) :
    Inside R (mat C.L b c f) := fun _ _ => R.algebraMap_mem _

theorem inside_of_mat_mul {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V]
    [Fintype i] [DecidableEq i] [Fintype l] [DecidableEq l]
    (b : Basis i k U) (c : Basis l k V) {f : U →ₗ[k] V} (hf : Function.Injective f)
    (h : Inside R (mat C.L b c f * A)) : Inside R A := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have := (inside_mat c b g).mul h
  rwa [← Matrix.mul_assoc, ← mat_comp, hg, mat_id, Matrix.one_mul] at this
end

def Contained (F : C.Frame X D) (R : Subalgebra k C.L) : Prop :=
  Inside R F.forward ∧ Inside R F.backward

namespace Contained

variable {R : Subalgebra k C.L}

theorem sub (h : F'.Contained R) (f : X.Hom X') (hf : Function.Injective f) :
    F.Contained R := by
  constructor
  · apply inside_of_mat_mul F.b F'.b (f := f.toLinearMap) hf
    rw [natural_forward]
    exact h.1.mul (inside_mat _ _ _)
  · apply inside_of_mat_mul F.c F'.c (F.map_injective F' f hf)
    rw [← natural_backward]
    exact h.2.mul (inside_mat _ _ _)

theorem change (h : F.Contained R) (F' : C.Frame X D') : F'.Contained R :=
  h.sub (.id _) (fun _ _ => id)

theorem prod {D₀ : WD k W} (h : F.Contained R) (h' : F'.Contained R)
    (P : C.Frame (X.prod X') D₀) : P.Contained R := by
  let i := X.inl X'
  let j := X.inr X'
  let f := X.fst X'
  let g := X.snd X'
  have e :
      mat C.L F.b P.b i.toLinearMap * mat C.L P.b F.b f.toLinearMap +
      mat C.L F'.b P.b j.toLinearMap * mat C.L P.b F'.b g.toLinearMap = 1 := by
    have e₀ : i.toLinearMap ∘ₗ f.toLinearMap + j.toLinearMap ∘ₗ g.toLinearMap =
        LinearMap.id :=
      LinearMap.ext fun z => Prod.ext (add_zero z.1) (zero_add z.2)
    rw [← mat_comp, ← mat_comp, ← map_add, e₀, mat_id]
  constructor
  · rw [← Matrix.one_mul P.forward, ← e, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc (mat C.L F'.b P.b _), natural_forward, natural_forward]
    exact ((inside_mat _ _ _).mul (h.1.mul (inside_mat _ _ _))).add
      ((inside_mat _ _ _).mul (h'.1.mul (inside_mat _ _ _)))
  · rw [← Matrix.mul_one P.backward, ← e, Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc _ (mat C.L F'.b P.b _),
      natural_backward, natural_backward]
    exact (((inside_mat _ _ _).mul h.2).mul (inside_mat _ _ _)).add
      (((inside_mat _ _ _).mul h'.2).mul (inside_mat _ _ _))

theorem tensor (h : F.Contained R) (h' : F'.Contained R) : (F.tensor F').Contained R := by
  have e : (F.tensor F').forward = F.forward ⊗ₖ F'.forward := map_kron ..
  have b : (F.tensor F').backward = F.backward ⊗ₖ F'.backward :=
    backward_eq _ (by erw [e, ← Matrix.mul_kronecker_mul,
      forward_backward, forward_backward, Matrix.one_kronecker_one]; rfl)
  rw [Contained, e, b]
  exact ⟨fun _ _ => R.mul_mem (h.1 _ _) (h'.1 _ _),
    fun _ _ => R.mul_mem (h.2 _ _) (h'.2 _ _)⟩

theorem dual (h : F.Contained R) : F.dual.Contained R := by
  have e : F.dual.forward = F.backwardᵀ := rfl
  have b : F.dual.backward = F.forwardᵀ :=
    backward_eq _ (by erw [e, ← Matrix.transpose_mul, forward_backward, Matrix.transpose_one]; rfl)
  rw [Contained, e, b]
  exact ⟨fun _ _ => h.2 _ _, fun _ _ => h.1 _ _⟩

end Contained

variable (F)

private def dataSet : Set C.L :=
  Set.range (Function.uncurry F.forward) ∪ Set.range (Function.uncurry F.backward)

private theorem finite_dataSet : F.dataSet.Finite := (Set.finite_range _).union (Set.finite_range _)

private theorem contained_dataSet {R : Subalgebra k C.L} (h : F.dataSet ⊆ R) :
    F.Contained R :=
  ⟨fun i j => h (.inl ⟨(i,j),rfl⟩),fun i j => h (.inr ⟨(i,j),rfl⟩)⟩

theorem exists_contained (X : FRep k Γ)
    (hadm : ∀ Y, X.TensorGenerated Y → ∃ D, Nonempty (C.Frame Y D)) :
    ∃ R : Subalgebra k C.L, Algebra.FiniteType k R ∧
      ∀ Y, X.TensorGenerated Y → ∀ {D} (F : C.Frame Y D), F.Contained R := by
  obtain ⟨_,⟨H⟩⟩ := hadm _ .self
  obtain ⟨_,⟨I⟩⟩ := hadm _ .one
  let s := H.dataSet ∪ I.dataSet
  have hs : s.Finite := H.finite_dataSet.union I.finite_dataSet
  let R := Algebra.adjoin k s
  have h : H.Contained R := H.contained_dataSet
    (Set.subset_union_left.trans Algebra.subset_adjoin)
  have i : I.Contained R := I.contained_dataSet
    (Set.subset_union_right.trans Algebra.subset_adjoin)
  refine ⟨R, R.fg_iff_finiteType.mp ⟨hs.toFinset,by rw [hs.coe_toFinset]⟩, ?_⟩
  intro Y hg
  induction hg with
  | self => exact fun F => h.change F
  | one => exact fun F => i.change F
  | prod a b x y =>
    obtain ⟨_,⟨A⟩⟩ := hadm _ a
    obtain ⟨_,⟨B⟩⟩ := hadm _ b
    exact fun F => (x A).prod (y B) F
  | tensor a b x y =>
    obtain ⟨_,⟨A⟩⟩ := hadm _ a
    obtain ⟨_,⟨B⟩⟩ := hadm _ b
    exact fun F => ((x A).tensor (y B)).change F
  | dual a x =>
    obtain ⟨_,⟨A⟩⟩ := hadm _ a
    exact fun F => (x A).dual.change F
  | sub a h x =>
    obtain ⟨_,⟨A⟩⟩ := hadm _ a
    obtain ⟨f,hf⟩ := h
    exact fun _ => (x A).sub f hf

end OAI.NumberTheory.Langlands.LocalWD.Comparison.Frame
