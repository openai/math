module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Varieties.Matrix
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Motion

/-!
# Realizing cohomology by loop matrices

At a base point coming from K, there is a matrix representation of
the loop group such that at every K-point the appropriate loops give
a matrix model of cohomology.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Varieties

open CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory Var Module

set_option autoImplicit false

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {p : ℕ} [Fact p.Prime] (s : Seat K p)

@[expose] public def Seat.op (σ : AbsGal K) : Cp p →+* Cp p :=
  MulSemiringAction.toRingHom _ _ (s.j.galMap σ)

variable [Cohomology] [FiniteDimensionality]
  {R : Type} [CommRing R] (Y : Var R)
  (l : ℕ) [Fact l.Prime] (i : ℕ) (o : etale.Pt (spec R))

public structure LoopMatrices where
  n : ℕ
  rep : Loop o →* Matrix (Fin n) (Fin n) ℚ_[l]
  continuous : Continuous rep
  shows (x : R →+* K) (z : R →+* Cp p) (hz : s.incl.comp x = z)
    (X : Var K) (b : Y.BaseOver x X)
    (a : Journey o (node z)) (c : AbsGal K → Loop o)
    (hc : ∀ σ, ∃ e, Carries a (c σ) (hop _ _ (sp (s.op σ)) e)) :
    Shows X i (fun σ => rep (c σ))

variable {Y l i}

public theorem loopMatrices (m : Y.Motion l i) (x₀ : R →+* K) :
    Nonempty (LoopMatrices s Y l i (visit x₀ (AlgClosure K))) := by
  let o := visit x₀ (AlgClosure K)
  have : FiniteDimensional ℚ_[l] (m.V o) :=
    Module.Finite.equiv (m.identify (Y.changeOver x₀) _).symm
  let b := Module.finBasis ℚ_[l] (m.V o)
  refine ⟨⟨_, (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (m.rep o), ?_, ?_⟩⟩
  · refine continuous_matrix fun i j => ?_
    change Continuous (fun a => LinearMap.toMatrix b b (m.rep o a) i j)
    simp only [LinearMap.toMatrix_apply]
    exact m.continuous o (b j) (b.coord i)
  intro x z hz X f a c hc
  have e : s.bar.comp ((algebraMap K _).comp x) = z := by rw [←RingHom.comp_assoc,s.agree,hz]
  let j := hop (visit x (AlgClosure K)) (node z) (sp s.bar) (congrArg sp e)
  refine Shows.of_matches b (fun σ => m.rep o (c σ))
    ((m.tr a).trans ((m.tr j).symm.trans (m.identify f _))) (fun σ => ?_)
  obtain ⟨ez,d⟩ := hc σ
  refine (m.conjugate a _ _ d).trans ((m.conjugate j _ _ ?_).symm.trans (m.identify_gal f σ))
  have h : s.bar.comp σ = (s.op σ).comp s.bar := RingHom.ext (s.equiv σ)
  exact carries_hop _ _ _ _ _ (turn_square x σ) _ ez (congrArg sp h)
end OAI.NumberTheory.Langlands.WeightMonodromy.Varieties
