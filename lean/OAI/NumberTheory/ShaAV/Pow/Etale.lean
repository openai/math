module

public import OAI.NumberTheory.ShaAV.Pow.InfKernel
public import Mathlib.AlgebraicGeometry.Group.Smooth

/-!
# Étaleness and surjectivity of multiplication

We prove étaleness using infinitesimal lifting. A preliminary lift exists by
smoothness of the abelian variety; multiplication acts invertibly on the
kernel of reduction, so we can correct this lift uniquely.
-/

@[expose] public section

noncomputable section

namespace SAV.AbVar

open CategoryTheory AlgebraicGeometry
open scoped MonObj

variable {k : Type} [Field k] (A : AbVar k)

/-- Multiplication by `n`. -/
def times (n : ℕ) : A.sch ⟶ A.sch := (𝟙 _) ^ n

lemma comp_times (n : ℕ) {X : Over (Spec (.of k))} (f : X ⟶ A.sch) :
    f ≫ A.times n = f ^ n := by
  rw [times, MonObj.comp_pow, Category.comp_id]


lemma times_proper (n : ℕ) : IsProper (A.times n).left := by
  have : IsProper ((A.times n).left ≫ A.sch.hom) := by
    rw [(A.times n).w]
    infer_instance
  exact IsProper.of_comp _ A.sch.hom

open Infinitesimal

lemma underlying_nsmul (n : ℕ) {R : Type} [CommRing R] [Algebra k R]
    (x : A.Point R) :
    underlying A (n • x) = underlying A x ≫ (A.times n).left :=
  congr($(A.comp_times n (Additive.toMul x)).left).symm

variable [CharZero k]

private lemma unique_lift {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    {n : ℕ} (hn : 0 < n) (φ : R →ₐ[k] S) (hs : Function.Surjective φ)
    (h₂ : RingHom.ker φ ^ 2 = ⊥) (u q : A.Point R)
    (hu : A.map φ q = n • A.map φ u) :
    ∃! v : A.Point R, n • v = q ∧ A.map φ v = A.map φ u := by
  have h : A.map φ (q - n • u) = 0 := by rw [map_sub, map_nsmul, hu, sub_self]
  obtain ⟨x, hx, nx⟩ := (divide_kernel A φ hs h₂ hn _ h).1
  have nsum : n • (x + u) = q := by rw [smul_add, nx, sub_add_cancel]
  have msum : A.map φ (x + u) = A.map φ u := by rw [map_add, hx, zero_add]

  refine ⟨x + u, ⟨nsum, msum⟩, ?_⟩
  rintro v ⟨nv, mv⟩
  have h' : A.map φ (v - (x + u)) = 0 := by rw [map_sub, mv, msum, sub_self]
  exact sub_eq_zero.mp ((divide_kernel A φ hs h₂ hn _ h').2
    (by rw [smul_sub, nv, nsum, sub_self]))

-- Lift formulation on scheme morphisms, given a preliminary lift.
private lemma unique_geom_lift
    {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    {n : ℕ} (hn : 0 < n) (φ : R →ₐ[k] S) (hs : Function.Surjective φ)
    (h₂ : RingHom.ker φ ^ 2 = ⊥) (u q : A.Point R)
    (hu : Join.ιφ φ ≫ underlying A q =
      (Join.ιφ φ ≫ underlying A u) ≫ (A.times n).left) :
    ∃! v : Spec (.of R) ⟶ A.sch.left, v ≫ (A.times n).left = underlying A q ∧
      Join.ιφ φ ≫ v = Join.ιφ φ ≫ underlying A u := by
  have hm : A.map φ q = n • A.map φ u := by
    apply underlying_inj A
    rw [underlying_nsmul]
    exact hu
  obtain ⟨v, ⟨nv, mv⟩, uniq⟩ := A.unique_lift hn φ hs h₂ u q hm
  refine ⟨underlying A v, ⟨by rw [← underlying_nsmul, nv],
    congrArg (underlying A) mv⟩, ?_⟩

  rintro z ⟨nz, mz⟩
  have hz : z ≫ A.sch.hom = (spec k R).hom := by
    rw [← (A.times n).w, ← Category.assoc, nz]
    exact (Additive.toMul q).w
  let x : A.Point R := Additive.ofMul (Over.homMk z hz)
  have hx : n • x = q := by
    apply underlying_inj A
    rw [underlying_nsmul]
    exact nz
  exact congrArg (underlying A) (uniq x ⟨hx, underlying_inj A mz⟩)

/-- Multiplication is étale. -/
lemma times_etale {n : ℕ} (hn : 0 < n) : Etale (A.times n).left := by
  have : GrpObj (Over.mk A.sch.hom) := A.group
  have : Smooth A.sch.hom := smooth_of_grpObj _
  have := LocallyOfFiniteType.isLocallyNoetherian A.sch.hom
  have := A.times_proper n
  apply etale_of_lift
  intro R I h₂ P Q hs U hU hP
  obtain ⟨L, hL, hLP⟩ := smooth_lift A.sch.hom I h₂ P (Q ≫ A.sch.hom)
    (by rw [← Category.assoc, ← hs, Category.assoc, (A.times n).w]) hU hP
  obtain ⟨a, ha⟩ := Spec.map_surjective (Q ≫ A.sch.hom)
  letI := a.hom.toAlgebra
  let q : A.Point R := Additive.ofMul (Over.homMk Q ha.symm)
  let u : A.Point R := Additive.ofMul (Over.homMk L (hL.trans ha.symm))
  subst P
  apply A.unique_geom_lift hn (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective _ u q hs.symm
  change RingHom.ker (Ideal.Quotient.mk I) ^ 2 = ⊥
  rw [Ideal.mk_ker, h₂]

/-- Multiplication is surjective by openness, closedness and connectedness. -/
lemma times_surj {n : ℕ} (hn : 0 < n) : Surjective (A.times n).left := by
  have := A.times_proper n
  have := A.times_etale hn
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.sch.hom
  have h : IsClopen (Set.range (A.times n).left) :=
    ⟨(A.times n).left.isClosedMap.isClosed_range, (A.times n).left.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (h.eq_univ (Set.range_nonempty _))⟩

end SAV.AbVar
