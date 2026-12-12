module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.FinBasis
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
import OAI.NumberTheory.Transcendence.Geo.An.SFT

/-! # Constructing gauge subquotients
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Function Module Matrix

variable
  {m n p : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  [DecidableEq p] [Fintype p]

lemma Groups.RSys.Subquotient.sum_linear
    {L : IntermediateField ℚ ℂ} {I : Type*}
    {X : RSys L I m} {Y : RSys L I n} {Z : RSys L I p}
    {k : Type*} [Field k] (s : k →+* ℂ)
    {U V W : Type*}
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {a : Basis m k U} {b : Basis n k V} {c : Basis p k W}
    {f : U →ₗ[k] W} {g : V →ₗ[k] W}
    (hf : X.IsHom Z (LinearMap.toMatrixOver s a c f))
    (hg : Y.IsHom Z (LinearMap.toMatrixOver s b c g))
    (hi : Injective (f.coprod g)) : (X.sum Y).Subquotient Z := by
  refine .of_mono ?_ ((LinearMap.injective_toMatrixOver_mulVec s (a.prod b) c _).mpr hi)
  convert hf.fromCols hg using 1
  ext i (j | j) <;> simp [LinearMap.toMatrixOver_apply]

namespace Betti
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (R : Type) [Ring R] {i : ℤ}

lemma pullH_const_eq_zero (y : Y) (hi : i ≠ 0) :
    pullH R (ContinuousMap.const X y) i = 0 := by
  have : Subsingleton (cohom R Unit i) := cohom_subsingleton_unit hi
  apply LinearMap.ext
  intro v
  rw [show ContinuousMap.const X y = (ContinuousMap.const Unit y).comp (.const X ()) from rfl,
    pullH_comp_apply, Subsingleton.elim (pullH _ _ _ v) 0, map_zero]
  rfl

lemma pullH_independent [Nonempty X] [Nonempty Y] (hi : i ≠ 0)
    (p : C(Z, X)) (q : C(Z, Y)) (e : Z ≃ₜ X × Y)
    (he : ∀ z, (p z, q z) = e z) (x : cohom R X i) (y : cohom R Y i)
    (h : pullH R p i x + pullH R q i y = 0) : x = 0 ∧ y = 0 := by
  have aux (T : Type) [TopologicalSpace T] (a : C(T,X)) (b : C(T,Y)) :
      pullH R a i x + pullH R b i y = 0 := by
    let f : C(T,Z) := ⟨fun t => e.symm (a t, b t), by fun_prop⟩
    have hab (t) : (p (f t), q (f t)) = (a t, b t) :=
      (he _).trans (e.apply_symm_apply _)
    rw [← show p.comp f = a from ContinuousMap.ext fun t => congrArg Prod.fst (hab t),
      ← show q.comp f = b from ContinuousMap.ext fun t => congrArg Prod.snd (hab t),
      pullH_comp_apply, pullH_comp_apply, ← map_add, h, map_zero]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨by simpa [pullH_const_eq_zero R _ hi] using aux X (.id _) (.const _ y₀),
    by simpa [pullH_const_eq_zero R _ hi] using aux Y (.const _ x₀) (.id _)⟩

end Betti

namespace Cell
open MonoidalCategory Betti

variable {K : Type} [Field K] (s : K →+* ℂ)
  {X Y : Cell (SchFT K)} {A B : SchFT K} {i j k : ℤ}

lemma isomorphic_gsys_pull (f : X ⟶ Y) (a : Y.BBasis s i m) (b : X.BBasis s i n)
    (hf : Bijective (pullB (Sp.pt s) ℚ i f)) :
    (Y.gsys s i a).Isomorphic (X.gsys s i b) :=
  (isHom_gsys_pull s f a b).isomorphic ((LinearMap.bijective_toMatrixOver_mulVec ..).mpr hf)

lemma isomorphic_gsys_iso (e : X ≅ Y) (a : X.BBasis s i m) (b : Y.BBasis s i n) :
    (X.gsys s i a).Isomorphic (Y.gsys s i b) :=
  isomorphic_gsys_pull s e.inv a b (pullBIso _ ℚ i e.symm).bijective

lemma isomorphic_gsys_basis (a : X.BBasis s i m) (b : X.BBasis s i n) :
    (X.gsys s i a).Isomorphic (X.gsys s i b) :=
  isomorphic_gsys_iso s (Iso.refl _) a b

lemma subquotient_gsys_mono (f : X ⟶ Y) (a : Y.BBasis s i m) (b : X.BBasis s i n)
    (hf : Injective (pullB (Sp.pt s) ℚ i f)) :
    (Y.gsys s i a).Subquotient (X.gsys s i b) :=
  .of_mono (isHom_gsys_pull s f a b) ((LinearMap.injective_toMatrixOver_mulVec ..).mpr hf)

lemma subquotient_gsys_epi (f : X ⟶ Y) (a : Y.BBasis s i m) (b : X.BBasis s i n)
    (hf : Surjective (pullB (Sp.pt s) ℚ i f)) :
    (X.gsys s i b).Subquotient (Y.gsys s i a) :=
  .of_epi (isHom_gsys_pull s f a b) ((LinearMap.surjective_toMatrixOver_mulVec ..).mpr hf)

lemma subquotient_gsys_single (f : B ⟶ A)
    (a : (single A).BBasis s i m) (b : (single B).BBasis s i n)
    (hf : Injective (pullH ℚ (f.an (Sp.pt s)) i)) :
    ((single A).gsys s i a).Subquotient ((single B).gsys s i b) :=
  subquotient_gsys_mono s (singleMap f) a b fun x y h =>
    (singleB (Sp.pt s) ℚ i A).injective
      (hf (by rw [← singleB_pullB, ← singleB_pullB, h]))

lemma subquotient_gsys_tens [KunB] (h : i + j = k) (a : X.BBasis s i m) (b : Y.BBasis s j n)
    (c : (X ⊗ Y).BBasis s k p) :
    ((X.gsys s i a).tens (Y.gsys s j b)).Subquotient ((X ⊗ Y).gsys s k c) :=
  .of_mono (isHom_gsys_cross s h a b c)
    ((LinearMap.injective_toMatrixOver_mulVec ..).mpr (kunιB_injective ..))

lemma subquotient_gsys_prod [HBFinite] [KunB] (h : i + j = k)
    (a : (single A).BBasis s i m) (b : (single B).BBasis s j n)
    (c : (single (A.prod B)).BBasis s k p) :
    (((single A).gsys s i a).tens ((single B).gsys s j b)).Subquotient
      ((single (A.prod B)).gsys s k c) :=
  (subquotient_gsys_tens s h a b (finBBasis ..)).trans
    (isomorphic_gsys_iso s (tensorSingleIso (SFT.prodFunctor _) A B) _ c).subquotient

lemma subquotient_gsys_sum [Nonempty (A.pt (Sp.pt s))] [Nonempty (B.pt (Sp.pt s))] (hi : i ≠ 0)
    (a : (single A).BBasis s i m) (b : (single B).BBasis s i n)
    (c : (single (A.prod B)).BBasis s i p) :
    (((single A).gsys s i a).sum ((single B).gsys s i b)).Subquotient
      ((single (A.prod B)).gsys s i c) := by
  refine .sum_linear _ (isHom_gsys_pull s (singleMap (SFT.fst A B)) a c)
    (isHom_gsys_pull s (singleMap (SFT.snd A B)) b c) ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,y⟩ h
  have h' := congrArg (singleB (Sp.pt s) ℚ i _) h
  rw [LinearMap.coprod_apply, map_add, singleB_pullB, singleB_pullB, map_zero] at h'
  obtain ⟨hx,hy⟩ := pullH_independent ℚ hi _ _ (SFT.prodPtHomeo A B (Sp.pt s))
    (fun _ => rfl) _ _ h'
  rw [LinearEquiv.map_eq_zero_iff] at hx hy
  exact Prod.ext hx hy

end Cell
end OAI.NumberTheory.Transcendence
