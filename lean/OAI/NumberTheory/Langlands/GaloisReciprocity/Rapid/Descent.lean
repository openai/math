module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid.Statement
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Cycles
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.GlobalBase
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Counting Frobenius fixed points by residue points

Elementary descent: for a field extension K → L and a scheme,
K-points can be detected among L-points using a field endomorphism
with fixed field K. By factoring through affine charts.
Apply with the finite-field Frobenius in an algebraic closure.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid
open _root_.NumberField AlgebraicGeometry.Langlands.EtaleTheory _root_.CategoryTheory

open AG Space

section Fixed
variable {K L : Type} [Field K] [Field L] {X : Space ℤ} [IsScheme X]
  (f : K →+* L)

private abbrev af := CommAlgCat.ofHom f.toIntAlgHom

omit [IsScheme X] in
private theorem chart {A} (x : X A) (hx : IsChart x) (y : X (.of ℤ K))
    (p) (h : point y p ∈ Set.range (point x)) :
    ∃ i, X.map i x = y := by
  refine hx.factor y ?_
  rintro _ ⟨q, rfl⟩
  rwa [show q = p from Subsingleton.elim (α := PrimeSpectrum K) _ _]

private theorem sep : Function.Injective (X.map (af f)) := by
  intro y z h
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum L) := inferInstance
  obtain ⟨A, x, hx, h0⟩ := IsScheme.exists_chart (point (X.map (af f) y) p)
  obtain ⟨i, rfl⟩ := chart x hx y _ (by rw [point_map] at h0; exact h0)
  rw [h, point_map] at h0
  obtain ⟨j, rfl⟩ := chart x hx z _ h0
  rw [← map_comp, ← map_comp] at h
  have e := hx.map_injective h
  congr 2
  exact CommAlgCat.hom_ext (AlgHom.ext fun a =>
    f.injective (congrArg (fun m => m.hom a) e))

private theorem separated {x y : spec K ⟶ X} (e : sp f ≫ x = sp f ≫ y) : x = y := by
  obtain ⟨x, rfl⟩ := (pointEquiv X _).surjective x
  obtain ⟨y, rfl⟩ := (pointEquiv X _).surjective y
  rw [show x = y from sep f <| (pointEquiv X _).injective <|
    (ofPoint_map (af f) x).trans (e.trans (ofPoint_map (af f) y).symm)]

private theorem lift (σ : L →+* L) (fix : ∀ z, σ z = z → ∃ a, f a = z)
    (x : spec L ⟶ X) (h : sp σ ≫ x = x) : ∃ y, sp f ≫ y = x := by
  obtain ⟨x, rfl⟩ := (pointEquiv X _).surjective x
  have e : X.map (af σ) x = x :=
    (pointEquiv X _).injective ((ofPoint_map _ _).trans h)
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum L) := inferInstance
  obtain ⟨A, a, ha, h0⟩ := IsScheme.exists_chart (point x p)
  obtain ⟨i, rfl⟩ := chart a ha x _ h0
  rw [← map_comp] at e
  have t := ha.map_injective e
  let g := AlgEquiv.ofInjective f.toIntAlgHom f.injective
  let j := CommAlgCat.ofHom <| g.symm.toAlgHom.comp <| i.hom.codRestrict _ fun b =>
    fix _ (congrArg (fun m => m.hom b) t)
  have ji : j ≫ af f = i := CommAlgCat.hom_ext <| AlgHom.ext fun b =>
    congrArg Subtype.val (g.apply_symm_apply ⟨_, _⟩)

  refine ⟨ofPoint (X.map j a), (ofPoint_map (af f) _).symm.trans ?_⟩
  rw [← map_comp, ji]
  rfl

end Fixed

open Hasse.Special

section Fields

variable {k : Type} [Field k] [Finite k]
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  {K : Type} [Field K] [Finite K] [Algebra k K]

private theorem fixed_equiv (X : Var k) {n : ℕ} (h : Nat.card K = Nat.card k ^ n) :
    Nonempty (Point K X ≃ {x : Point Ω X // frob^[n] x = x}) := by
  let t : K →ₐ[k] Ω := IsAlgClosed.lift
  let := t.toRingHom.toAlgebra
  have : IsScalarTower k K Ω := .of_algebraMap_eq fun x => (t.commutes x).symm
  have : Algebra.IsAlgebraic K Ω := .tower_top (K := k) K
  have := X.qcSep
  let σ := (finiteFrob K Ω).symm
  have e (x : Point Ω X) :
      frob^[n] x = x ↔ sp σ ≫ x.left = x.left := by
    let τ := finiteFrob k Ω ^ n
    have eq : (σ : Ω →+* Ω) = (τ.symm : Ω →+* Ω) := by
      refine RingHom.ext fun a => τ.injective ?_
      change τ (σ a) = τ (τ.symm a)
      rw [τ.apply_symm_apply, finiteFrob_pow_apply, ← h, ← finiteFrob_apply]
      exact (finiteFrob K Ω).apply_symm_apply _
    rw [Hasse.Special.iterate, inv_pow, eq]
    exact ⟨congrArg Over.Hom.left, fun h => Over.OverMorphism.ext h⟩
  have tower : sp (algebraMap K Ω) ≫ sp (algebraMap k K) = sp (algebraMap k Ω) :=
    congrArg sp (IsScalarTower.algebraMap_eq k K Ω).symm
  let map (x : Point K X) : Point Ω X :=
    Over.homMk (sp (algebraMap K Ω) ≫ x.left) (by erw [Category.assoc, Over.w]; exact tower)
  have fixed (x) : frob^[n] (map x) = map x := by
    have g : (σ : Ω →+* Ω).comp (algebraMap K Ω) = algebraMap K Ω := RingHom.ext σ.commutes
    apply (e _).mpr
    dsimp only [map, Over.homMk_left]
    erw [← Category.assoc, ← sp_comp, g]
    rfl
  refine ⟨Equiv.ofBijective (fun x => ⟨map x, fixed x⟩) ⟨?_, ?_⟩⟩
  · exact fun _ _ b => Over.OverMorphism.ext <|
      separated (algebraMap K Ω) (congrArg (fun a => a.val.left) b)
  · rintro ⟨x, hx⟩
    have fix (z) (hz : σ z = z) : ∃ a, algebraMap K Ω a = z :=
      exists_algebraMap_eq_of_finiteFrob K Ω z
        ((congrArg (finiteFrob K Ω) hz).symm.trans ((finiteFrob K Ω).apply_symm_apply _))
    obtain ⟨y, hy⟩ := lift (algebraMap K Ω) σ fix x.left ((e _).mp hx)
    refine ⟨Over.homMk y ?_, Subtype.ext (Over.OverMorphism.ext hy)⟩
    change y ≫ X.obj.hom = sp (algebraMap k K)
    apply separated (algebraMap K Ω)
    rw [← Category.assoc, hy, tower]
    exact Over.w _

end Fields

theorem points_equiv {F : Type} [Field F] [NumberField F] {v : FinPlace F}
    {k K Ω : Type} [Field k] [Field K] [Field Ω] [Finite k] [Finite K]
    [Algebra k Ω] [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω]
    {Y : Var (RingAt v)} {X : Var k} {r : RingAt v →+* k}
    (b : Y.BaseOver r X) (f : k →+* K)
    {n : ℕ} (h : Nat.card K = Nat.card k ^ n) :
    Nonempty (Points Y (f.comp r) ≃ {x : Point Ω X // frob^[n] x = x}) := by
  let := f.toAlgebra
  let g (x : Point K X) : Points Y (f.comp r) :=
    ⟨x.left ≫ b.top, by erw [Category.assoc, b.sq.w, ← Category.assoc, Over.w]; rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y e
      exact Over.OverMorphism.ext (b.sq.hom_ext (congrArg Subtype.val e) (by rw [Over.w, Over.w]))
    · rintro ⟨y, ey⟩
      exact ⟨Over.homMk (b.sq.lift y (sp f) ey) (b.sq.lift_snd ..),
        Subtype.ext (b.sq.lift_fst ..)⟩
  exact ⟨(Equiv.ofBijective g hg).symm.trans (fixed_equiv X h).some⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Rapid
