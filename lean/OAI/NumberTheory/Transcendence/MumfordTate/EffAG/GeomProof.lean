module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.CoordTest
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.ProjectiveTest
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.ViewProof
public import OAI.NumberTheory.Transcendence.Eff.MvRelations

/-! # Tests for framed presentations

Assemble the geometric tests. Reduces formal smoothness and formal
étaleness with a ring view to a semidecision procedure on polynomial
rings from `Eff.MvRelations`. For formal coordinates and charts, apply
these tests to a presentation relative to the polynomial algebra.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.GeomTest

open AGFrame Symbolic

theorem formalSemi :
    Can (ER R, RR S, ALL φ : R →+* S, INPUT _v : RingView φ,
      semi φ.FormallySmooth ∧ₑ semi φ.FormallyEtale) := by
  eff_intro' R S φ v
  let := φ.toAlgebra
  let e : v.eqns.Ring ≃ₐ[R] S :=
    { v.iso with commutes' := DFunLike.congr_fun v.iso_base }
  eff_change semi (Algebra.FormallySmooth R S) ∧ₑ semi (Algebra.FormallyEtale R S)
  rw [← Algebra.FormallySmooth.iff_of_equiv e, ← Algebra.FormallyEtale.iff_of_equiv e]
  eff

open MvPolynomial

/-- Present a multivariate polynomial ring over any base ring. -/
def viewPoly (R : Type) [CommRing R] {ι : Type} {n : ℕ} (e : Fin n ≃ ι) :
    RingView (C (R := R) (σ := ι)) where
  n := n
  eqns := ⟨[]⟩
  gen := X ∘ e
  solves := AP.space_solves (m := n) _ _
  lift_exists ρ a _ := ⟨eval₂Hom ρ (a ∘ e.symm), by ext; simp, funext fun i => by simp⟩
  ext g h := by
    apply ringHom_ext
    · exact DFunLike.congr_fun g
    · intro i
      obtain ⟨j, rfl⟩ := e.surjective i
      exact congrFun h j

@[effect] theorem can_viewPoly :
    Can (RR R, ringOps R ⟶ₑ IDX ι, INPUT (n : ℕ) (e : Fin n ≃ ι), getE (viewPoly R e)) := by
  eff_intro' R ι n e
  eff_rep
  eff_change getE (AP.mk n (⟨[]⟩ : Eqns R (Fin n))) ∧ₑ
    getE ((X : ι → MvPolynomial ι R) ∘ e)
  eff

theorem formalCoordSemi :
    Can (VIEWER R S φ _v, FIN ι, INPUT z : ι → S,
      semi (φ.FormalCoord z) ∧ₑ semi (φ.FormalChart z)) := by
  unfold RingHom.FormalCoord RingHom.FormalChart
  eff_intro' R S φ v ι z
  eff_aux eff_obtain n e := can_equiv_fin ι
  eff_aux eff_obtain w _ := ViewProof.relative R _ _ (viewPoly R e) S (eval₂Hom φ z) φ
    (by ext; simp) v
  eff_apply formalSemi _ _ _ w <;> eff

theorem Formal.assemblyStep : Formal where
  task := by
    eff_intro' R S φ v
    eff_aux eff_have := formalSemi R S φ v
    eff_aux eff_have := formalCoordSemi R S φ v
    eff

theorem assemblyStep [SchAPI] [SubAPI] [RegAPI] [FullMapAPI]
    [ViewAPI] [AffineAPI] [Formal] : GeomAPI where
  idealOps := idealOps
  tests := by
    unfold geomTests
    eff [coordTests, smoothTests, sncTest, ProjectiveTest.tests]
  formal := Formal.task

end OAI.NumberTheory.Transcendence.Effective.GeomTest
