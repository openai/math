module

public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Valuation.ValuationSubring
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise

/-!
# Function field lemmas (finite generation, proper case extension)
-/

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type} [CommRing A] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp A)

public lemma essFiniteType_spFn [LocallyOfFinitePresentation π] :
    letI := π.spFn.toAlgebra
    Algebra.EssFiniteType A X.Fn := by
  change π.spFn.EssFiniteType
  rw [← Sp.toRingHom_pt π.spFn, ← π.pt_ptFn_sp]
  exact (π.fpAt (genericPoint X)).essFiniteType_affine

public lemma extends_ptFn [IsProper π] (V : ValuationSubring X.Fn)
    (h : ∀ a, π.spFn a ∈ V) :
    ∃ x : X.pt V, x.map (algebraMap V X.Fn) = X.ptFn := by
  obtain ⟨x, -, hx⟩ := (π.existsUnique_val (Sp.pt (π.spFn.codRestrict V h)) X.ptFn
    (by rw [π.pt_ptFn_sp, Sp.pt_map]; rfl)).exists
  exact ⟨x, hx⟩

end AlgebraicGeometry.Scheme.Hom
