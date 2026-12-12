module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.TraceKit
public import OAI.NumberTheory.Transcendence.Deep.Et.Along
public import OAI.NumberTheory.Transcendence.MumfordTate.M.StageCell
public import OAI.NumberTheory.Transcendence.Torsion.Components
public import OAI.NumberTheory.Transcendence.Geo.Betti.Integral

/-!
# Arithmetic transport on a measuring stage

Interface on the actual étale cohomology of the fibers.
Describes coordinates indexed by arithmetic paths and their behavior under
base change, including a path-connectivity assertion with compatibility
for classes defined on total spaces (`connect`).
-/

@[expose] public section
noncomputable section

open Matrix Module AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MeasureET
open MumfordTate.M

abbrev zPr (p : ℕ) [Fact p.Prime] : ZHat →+* ℤ_[p] := ZHat.proj ⟨p, Fact.out⟩
abbrev qPr (p : ℕ) [Fact p.Prime] : ZHat →+* ℚ_[p] := ZHat.localMap ⟨p, Fact.out⟩

/-- Coordinates on rational étale cohomology and its lattice at all geometric fibers,
relative to an arithmetic path. -/
structure BaseTransport (S : Stage) (I : Type) [Fintype I] [DecidableEq I]
    (K : TraceKit S.base.line S.a) where
  rhoC : K.Γ →* GL I ZHat
  basis {y} (p : ℕ) [Fact p.Prime] (g : K.Arrow y) :
    Basis I ℚ_[p] ((S.atPt y.x).ET p S.r)
  integral {y} (p : ℕ) [Fact p.Prime] (g : K.Arrow y) :
    IntegralBasis ((S.atPt y.x).etTower p S.r).toRat (basis p g)
  equivFun_pre {y} (p : ℕ) [Fact p.Prime] (g : K.Arrow y) (k β) :
    (basis p g).equivFun β = (GeneralLinearGroup.map (qPr p) (rhoC k)).val *ᵥ
      (basis p (K.pre g k)).equivFun β
  equivFun_change {y z : TracePt S.base.line} (p : ℕ) [Fact p.Prime]
      (f : y.Hom z) (g : K.Arrow y) (β) :
    (basis p (K.changePt f g)).equivFun ((S.change f.f f.map_x).pullET p S.r β) =
      (basis p g).equivFun β
  connect {y z : TracePt S.base.line}
      {A : Type} [CommRing A] [Algebra ℚ A] [PreconnectedSpace (Sp A)]
      (x : A) (hx : S.On x) (i : A →+* y.Ω) (j : A →+* z.Ω)
      (hi : i x = y.x) (hj : j x = z.x) (g : K.Arrow y) :
    ∃ h : K.Arrow z,
      (∀ (n : ℕ) [NeZero n] (b : A), b ^ n = 1 → ∀ (ζ : qbar),
        K.inc g ζ = i b → K.inc h ζ = j b) ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ)
        (β : (S.atPt y.x).ETZ p S.r) (a : (S.atPt x).Het (ZMod (p^n)) S.r),
        (S.change i hi).pullHet _ _ a = β n →
        ∃ γ : (S.atPt z.x).ETZ p S.r, (integral p h).coords γ = (integral p g).coords β ∧
          (S.change j hj).pullHet _ _ a = γ n

namespace BaseTransport

variable {S : Stage} {I : Type} [Fintype I] [DecidableEq I] {K : TraceKit S.base.line S.a}
  (T : BaseTransport S I K) {y z : TracePt S.base.line} (p : ℕ) [Fact p.Prime]

abbrev coord (g : K.Arrow y) := (T.integral p g).coords

theorem equivFun_toRat (g : K.Arrow y) (β) :
    (T.basis p g).equivFun (((S.atPt y.x).etTower p S.r).toRat β) =
      PadicInt.Coe.ringHom ∘ T.coord p g β :=
  funext fun i => ((T.integral p g).coords_apply β i).symm

theorem equivFun_basis (g : K.Arrow y) (i) :
    (T.basis p g).equivFun (T.basis p g i) = Pi.single i 1 := by
  funext j
  rw [Basis.equivFun_self, Pi.single_apply]
  simp only [eq_comm (a := i)]

theorem basis_change (f : y.Hom z) (g : K.Arrow y) (i) :
    T.basis p (K.changePt f g) i = (S.change f.f f.map_x).pullET p S.r (T.basis p g i) := by
  apply (T.basis p (K.changePt f g)).equivFun.injective
  rw [equivFun_change, equivFun_basis, equivFun_basis]

theorem basis_pre (g : K.Arrow y) (k) :
    (T.basis p g).toMatrix (T.basis p (K.pre g k)) =
      (GeneralLinearGroup.map (qPr p) (T.rhoC k)).val := by
  ext i j
  rw [Basis.toMatrix_apply, ← Basis.equivFun_apply, T.equivFun_pre p g k, equivFun_basis]
  simp

/-- The absolute Galois action at the anchor in the ET basis. -/
theorem basis_gal (σ : GQ) :
    let b := T.basis p K.start
    let f := TracePt.gal K.ha σ
    LinearMap.toMatrix b b ((S.change f.f f.map_x).pullET p S.r) =
      (GeneralLinearGroup.map (qPr p) (T.rhoC (K.sectionGal σ))).val := by
  dsimp only
  rw [← T.basis_pre p K.start, ← K.change_start]
  ext
  rw [LinearMap.toMatrix_apply, Basis.toMatrix_apply, basis_change]

theorem coord_change (f : y.Hom z) (g : K.Arrow y) (β) :
    T.coord p (K.changePt f g) ((S.change f.f f.map_x).pullETZ p S.r β) = T.coord p g β := by
  have h := T.equivFun_change p f g (((S.atPt y.x).etTower p S.r).toRat β)
  rw [Deep.ATower.Hom.rat_toRat, equivFun_toRat, equivFun_toRat] at h
  exact funext fun i => Subtype.ext (congrFun h i)

theorem coord_pre (g : K.Arrow y) (k β) :
    T.coord p g β = (GeneralLinearGroup.map (zPr p) (T.rhoC k)).val *ᵥ
      T.coord p (K.pre g k) β := by
  have h := T.equivFun_pre p g k (((S.atPt y.x).etTower p S.r).toRat β)
  rw [equivFun_toRat, equivFun_toRat] at h
  funext i
  apply Subtype.ext
  exact (congrFun h i).trans (PadicInt.Coe.ringHom.map_mulVec _ _ _).symm

end BaseTransport
end OAI.NumberTheory.Transcendence.MeasureET
