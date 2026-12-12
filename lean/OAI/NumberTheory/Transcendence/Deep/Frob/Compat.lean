module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Matrix
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar
public import OAI.NumberTheory.Transcendence.Deep.Frob.Integral
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap

/-!
# Frobenius compatibility predicates for absolute comparison

* `PP.Match`: elementwise, comparison lands in the crystalline period
  ring, and applying phi gives the comparison for the second argument.
* `PP.FrobMatrix`: matrix formulation.
* `PP.Integral`: required compatibility with the integral operations
  on a model, in the sense of Match, when the coefficients go to the
  integers of the maximal unramified extension.
* `PP.Crystalline`: package of conclusions on the rational Frobenius
  operator arising from a good model over ℤp; includes purity for
  singletons.

Also records steps of deduction: pp.Integral and suitable base change
yield rational operators satisfying all conditions in pp.Crystalline,
except purity. These operators are automatically injective (assuming
scalar-extension properties).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.PP

open Arith.Local Crys Cell
open Module (Basis)

variable {p : ℕ} [Fact p.Prime]
variable (pp : PP) {i : ℤ} {X : Cell (SchFT (Qpbar p))}

/-- Elementwise Frobenius compatibility for the comparison. -/
def Match (x y : X.HD i) : Prop :=
  ∃ c : BC p ⊗[ℚ_[p]] X.ET p i,
    tensorCoeff (BC p).val c = pp.full p X i x ∧
    tensorCoeff (BC p).val (tensorCoeff BC.φ c) = pp.full p X i y

namespace Match

section
variable [pp.Core]

lemma zero : pp.Match (0 : X.HD i) 0 := ⟨0, by simp [full_zero]⟩

variable {pp}

lemma add {x y x' y' : X.HD i} (h : pp.Match x y) (h' : pp.Match x' y') :
    pp.Match (x + x') (y + y') := by
  obtain ⟨c, hc, hc'⟩ := h
  obtain ⟨d, hd, hd'⟩ := h'
  exact ⟨c + d, by simp only [full_add, map_add, hc, hd, hc', hd', and_self]⟩

lemma pull {x y : X.HD i} (h : pp.Match x y)
    {X' : Cell (SchFT (Qpbar p))} (f : X' ⟶ X) :
    pp.Match (pullD i f x) (pullD i f y) := by
  obtain ⟨c, hc, hc'⟩ := h
  refine ⟨(pullETX (SFT.forget _) p i f).baseChange _ c, ?_, ?_⟩
  · rw [tensorCoeff_baseChange, full_pull, hc]
  · rw [tensorCoeff_baseChange, tensorCoeff_baseChange, full_pull, hc']

end

variable {pp} {x y : X.HD i}

lemma smul [pp.Scalar] (h : pp.Match x y) (a : ℚ_[p]) :
    pp.Match (algebraMap _ (Qpbar p) a • x) (algebraMap _ (Qpbar p) a • y) := by
  obtain ⟨c, hc, hc'⟩ := h
  exact ⟨a • c, by simp only [map_smul, full_smul, IsScalarTower.algebraMap_smul,
    hc, hc', and_self]⟩

lemma left_unique [pp.Basic] {x' : X.HD i}
    (h : pp.Match x y) (h' : pp.Match x' y) : x = x' := by
  obtain ⟨c, hc, hc'⟩ := h
  obtain ⟨d, hd, hd'⟩ := h'
  apply (pp.isBC p X i).field_injective
  rw [← hc, ← hd]
  exact congrArg _ (tensorCoeff_injective _ BC.φ_injective
    (tensorCoeff_injective _ Subtype.val_injective (hc'.trans hd'.symm)))

lemma right_unique [pp.Basic] {y' : X.HD i}
    (h : pp.Match x y) (h' : pp.Match x y') : y = y' := by
  obtain ⟨c, hc, hc'⟩ := h
  obtain ⟨d, hd, hd'⟩ := h'
  apply (pp.isBC p X i).field_injective
  rw [← hc', ← hd', tensorCoeff_injective _ Subtype.val_injective (hc.trans hd.symm)]

end Match

section Matrix

variable {I L : Type*} [Fintype I]

/-- Frobenius equation with de Rham matrix G in the column convention.
Here G is given in Qpbar, to be used e.g. after specializing at a
Teichmüller point. -/
def FrobMatrix (d : I → X.HD i) (b : Basis L ℚ_[p] (X.ET p i))
    (G : Matrix I I (Qpbar p)) : Prop :=
  ∃ C : Matrix L I (BC p),
    C.map (BC p).val = (pp.matrix d b).map (BD.inc p) ∧
    (C.map BC.φ).map (BC p).val =
      ((pp.matrix d b).map (BD.inc p)) * G.map (algebraMap _ (BD p))

lemma frobMatrix [pp.Scalar]
    (d : I → X.HD i) (G : Matrix I I (Qpbar p))
    (h : ∀ j, pp.Match (d j) (∑ k, G k j • d k))
    (b : Basis L ℚ_[p] (X.ET p i)) :
    pp.FrobMatrix d b G := by
  choose c hc hc' using h
  let C := (b.baseChange (BC p)).toMatrix c
  have hs (s : Finset I) (x : I → X.HD i) :
      pp.full p X i (∑ k ∈ s, x k) = ∑ k ∈ s, pp.full p X i (x k) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [pp.full_zero]
    | insert k s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, pp.full_add, ih]
  rw [FrobMatrix, pp.map_matrix]
  refine ⟨C, ?_, ?_⟩
  · ext i' j
    rw [Module.Basis.toMatrix_apply, ← hc, repr_tensorCoeff]
    rfl
  · ext i' j
    change ((BC p).val (BC.φ ((b.baseChange (BC p)).repr (c j) i'))) = _
    rw [← repr_tensorCoeff, ← repr_tensorCoeff, hc', hs, map_sum, Finsupp.finsetSum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [full_smul, ← IsScalarTower.algebraMap_smul (BD p), map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]
    rfl

end Matrix

variable {J : Type} [SmallCategory J]
    {R : Type} [CommRing R] {D : J ⥤ SchFT R} {A : Cell J}

/-- Maps into unramified integers compatibly with power maps. -/
def Lands (r : Power p R) (σ : R →+* Qpbar p) : Prop :=
  ∃ (u : R →+* integers (unram p)) (s : Power p (integers (unram p))),
    σ = (algebraMap _ (Qpbar p)).comp u ∧ u.comp r.φ = s.φ.comp u

lemma lands_zp : Lands (Power.zp p) (algebraMap _ (Qpbar p)) := by
  obtain ⟨g, hg⟩ := exists_geoFrob p
  let s : Power p (integers (unram p)) := {
    φ := MulSemiringAction.toRingHom (GQp p) _ g⁻¹
    modp := hg.dvd_unram }
  refine ⟨algebraMap _ _, s, IsScalarTower.algebraMap_eq _ _ _, RingHom.ext fun x => ?_⟩
  exact (smul_algebraMap g⁻¹ x).symm

/-- Compatibility for models over rings mapping into unramified integers. -/
def Integral (o : Op) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    {r : Power p R} {σ : R →+* Qpbar p}, Lands r σ →
    ∀ {J : Type} [SmallCategory J] {D : J ⥤ SchFT R}, Good D →
    ∀ {A : Cell J} {i : ℤ} (ψ : AbsPhi o r D A i)
      {X : Cell (SchFT (Qpbar p))}
      (f : Along X (A.map D) (Sp.map σ)) (x : (A.map D).HN i),
      pp.Match (X.fromN i (f.pullN i x)) (X.fromN i (f.pullN i (ψ.φN x)))

lemma match_of_cart [pp.Core] {σ : R →+* Qpbar p}
    {E : J ⥤ SchFT (Qpbar p)} (c : SFT.CartNat (Sp.map σ) E D)
    {x y : (A.map D).HN i}
    (h : pp.Match ((A.map E).fromN i ((A.cartAlong c).pullN i x))
      ((A.map E).fromN i ((A.cartAlong c).pullN i y)))
    (f : Along X (A.map D) (Sp.map σ)) :
    pp.Match (X.fromN i (f.pullN i x)) (X.fromN i (f.pullN i y)) := by
  let g := (A.isCart_cartAlong c).vertLift f
  rw [← (A.isCart_cartAlong c).lcomp_vertLift f,
    Along.pullN_apply, Along.pullN_apply, Along.pull_lcomp, Cx.Hom.comp_H]
  simpa only [pullD_fromN, Along.pullN_apply, AddMonoidHom.comp_apply] using h.pull g

section Rational

variable {D : J ⥤ SchFT ℤ_[p]} {Y : Cell (SchFT ℚ_[p])}

def toGeneric (a : Along Y (A.map D) (Sp.map (algebraMap ℤ_[p] ℚ_[p]))) (i : ℤ) :
    (A.map D).HN i →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] Y.HD i :=
  (Y.fromN i).comp (a.pullN i)

/-- Package for the rational operator on a generic fiber. -/
structure RationalPhi (o : Op)
    (a : Along Y (A.map D) (Sp.map (algebraMap ℤ_[p] ℚ_[p]))) (i : ℤ) where
  absPhi : AbsPhi o (Power.zp p) D A i
  φ : Y.HD i →ₗ[ℚ_[p]] Y.HD i
  compat (x) : φ (toGeneric a i x) = toGeneric a i (absPhi.φN x)

  match_phi {X : Cell (SchFT (Qpbar p))}
      (f : Along X Y (Sp.map (algebraMap ℚ_[p] (Qpbar p)))) (x : Y.HD i) :
    pp.Match (f.pullD i x) (f.pullD i (φ x))

variable {pp} {o : Op} {a : Along Y (A.map D) (Sp.map (algebraMap ℤ_[p] ℚ_[p]))}

lemma Integral.generic (ho : pp.Integral o) (h : Good D)
    (ψ : AbsPhi o (Power.zp p) D A i)
    (f : Along X Y (Sp.map (algebraMap ℚ_[p] (Qpbar p)))) (x) :
    pp.Match (f.pullD i (toGeneric a i x)) (f.pullD i (toGeneric a i (ψ.φN x))) := by
  have e : Sp.map (algebraMap ℚ_[p] (Qpbar p)) ≫ Sp.map (algebraMap ℤ_[p] ℚ_[p]) =
      Sp.map (algebraMap ℤ_[p] (Qpbar p)) := by
    rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq]
  have t := ho lands_zp h ψ (f.comp' a _ e) x
  rw [Along.pullN_comp', Along.pullN_comp'] at t
  rw [toGeneric, LinearMap.comp_apply, LinearMap.comp_apply, Along.pullD_fromN, Along.pullD_fromN]
  exact t

lemma Integral.rational [pp.Scalar] (ho : pp.Integral o) (h : Good D)
    (c : Complete p D)
    (b : IsBC (algebraMap ℤ_[p] ℚ_[p]) (toGeneric a i)) :
    Nonempty (pp.RationalPhi o a i) := by
  let ψ := c.phi o (Power.zp p) h.coord A i
  let α := (show (A.map D).HN i →ₗ[ℤ_[p]] (A.map D).HN i from ψ.φN)
  let g := b.lift ((toGeneric a i).comp α)
  have w (x) : g (toGeneric a i x) = toGeneric a i (ψ.φN x) := b.lift_apply _ x
  refine ⟨ψ, g, w, ?_⟩
  intro X f x
  induction x using b.induction with
  | add x y hx hy =>
    rw [map_add, map_add, map_add]
    exact hx.add hy
  | smul r x =>
    rw [map_smul g, w, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
    exact (ho.generic h ψ f x).smul r

lemma RationalPhi.injective [pp.Basic] (r : pp.RationalPhi o a i)
    (f : Along X Y (Sp.map (algebraMap ℚ_[p] (Qpbar p))))
    (hf : IsBC (algebraMap ℚ_[p] (Qpbar p)) (f.pullD i)) :
    Function.Injective r.φ :=
  fun x y e => hf.field_injective <|
    (r.match_phi f x).left_unique (by rw [e]; exact r.match_phi f y)

lemma RationalPhi.matrix [pp.Scalar] (r : pp.RationalPhi o a i)
    (f : Along X Y (Sp.map (algebraMap ℚ_[p] (Qpbar p))))
    {I L : Type*} [Fintype I] [DecidableEq I]
    (d : Basis I ℚ_[p] (Y.HD i)) (b : Basis L ℚ_[p] (X.ET p i)) :
    pp.FrobMatrix (fun j => f.pullD i (d j)) b
      ((LinearMap.toMatrix d d r.φ).map (algebraMap _ _)) := by
  apply frobMatrix
  intro j
  have h := r.match_phi f (d j)
  conv at h =>
    rhs
    rw [← d.sum_repr (r.φ (d j)), map_sum]
  simpa only [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.map_smulₛₗ] using h

/-- If two rational operators are obtained from different models
for the same cell, match uniqueness identifies them. -/
lemma RationalPhi.unique_φ [pp.Basic] (r : pp.RationalPhi o a i)
    {J' : Type} [SmallCategory J'] {D' : J' ⥤ SchFT ℤ_[p]} {A' : Cell J'}
    {a' : Along Y (A'.map D') (Sp.map (algebraMap ℤ_[p] ℚ_[p]))} {o' : Op}
    (r' : pp.RationalPhi o' a' i)
    (f : Along X Y (Sp.map (algebraMap ℚ_[p] (Qpbar p))))
    (hf : IsBC (algebraMap ℚ_[p] (Qpbar p)) (f.pullD i)) :
    r.φ = r'.φ :=
  LinearMap.ext fun _ => hf.field_injective <|
    (r.match_phi f _).right_unique (r'.match_phi f _)

end Rational

/-- Rationality and purity of the characteristic polynomial. -/
def Pure (i : ℤ) (χ : Polynomial ℚ_[p]) : Prop :=
  ∃ g : Polynomial ℚ, g.map (algebraMap ℚ ℚ_[p]) = χ ∧
    ∀ z : ℂ, (g.map (algebraMap ℚ ℂ)).IsRoot z → ‖z‖^2 = (p : ℝ) ^ i

/-- Absolute consequence package for one choice of operations. -/
structure Absolute (o : Op) : Prop where
  integral : pp.Integral o
  rational {p : ℕ} [Fact p.Prime] {J : Type} [SmallCategory J]
    {D : J ⥤ SchFT ℤ_[p]} (h : Good D) {A : Cell J}
    {Y : Cell (SchFT ℚ_[p])} {a : Along Y (A.map D) (Sp.map (algebraMap ℤ_[p] ℚ_[p]))}
    (ha : a.IsCart) (i : ℤ) : Nonempty (pp.RationalPhi o a i)
  pure {p : ℕ} [Fact p.Prime] (hp : 2 < p) {J : Type} [SmallCategory J]
    {D : J ⥤ SchFT ℤ_[p]} (h : Good D) {j : J}
    {Y : Cell (SchFT ℚ_[p])}
    {a : Along Y ((single j).map D) (Sp.map (algebraMap ℤ_[p] ℚ_[p]))}
    (ha : a.IsCart) {i : ℤ} (r : pp.RationalPhi o a i)
    {I : Type} [Fintype I] [DecidableEq I] (d : Basis I ℚ_[p] (Y.HD i)) :
    Pure i (LinearMap.toMatrix d d r.φ).charpoly

def Crystalline : Prop := ∃ o, pp.Absolute o

end OAI.NumberTheory.Transcendence.Deep.PP
