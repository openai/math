module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.URep.URepBasic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pole coefficients and scalar multiplicity
-/

public section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G]

private lemma iso_one {X : FRep ℂ G} (hX : X.Simple) :
    (∀ g, X.ρ g = 1) ↔ (1 : FRep ℂ G).Iso X := by
  constructor
  · intro h
    let := hX.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    let f := FRep.Hom.mk' 1 X (LinearMap.toSpanSingleton ℂ X x) (by
      intro g y; rw [FRep.ρ_one, h]; rfl)
    refine FRep.simple_one.iso hX (f := f) ?_
    intro h0
    have he : (1 : ℂ) • x = 0 := by
      change f (1 : ℂ) = 0
      rw [h0]
      rfl
    exact hx (by simpa using he)
  · rintro ⟨e⟩ g
    rw [← e.conj_apply_self, FRep.ρ_one]
    exact e.toLinearEquiv.conj_id

variable [TopologicalSpace G] (ρ : UDual G)

lemma UDual.trivial_iff :
    (∀ g, ρ.ρ g = 1) ↔ (1 : FRep ℂ G).Iso ρ.rep := by
  rw [← iso_one ρ.simple]
  apply forall_congr'
  intro g
  rw [← map_one ρ.ρ, ← map_one ρ.rep.ρ]
  exact Matrix.toEuclideanLin.injective.eq_iff.symm

namespace ArithmeticIntersections

lemma poleCoeff_eq (ρ : UDual G) : poleCoeff ρ = (1 : FRep ℂ G).homDim ρ.rep := by
  unfold poleCoeff
  split
  · rename_i h
    have e := ρ.trivial_iff.mp h
    rw [(FRep.Iso.refl 1).homDim e.symm, (FRep.simple_one (k := ℂ)).homDim_self, Nat.cast_one]
  · rename_i h
    rw [FRep.simple_one.homDim_zero ρ.simple (mt ρ.trivial_iff.mpr h), Nat.cast_zero]

open scoped Classical in
lemma poleCoeff_ite_of_iso (e : UDual G) (he : (1 : FRep ℂ G).Iso e.rep) :
    poleCoeff ρ = if ρ = e then 1 else 0 := by
  have heq : (∀ g, ρ.ρ g = 1) ↔ ρ = e := by
    rw [ρ.trivial_iff, ← ρ.iso_iff e]
    exact ⟨fun h => h.symm.trans he, fun h => he.trans h.symm⟩
  simp [poleCoeff, heq]

lemma poleCoeff_mul_dim : poleCoeff ρ * ρ.dim = poleCoeff ρ := by
  unfold poleCoeff
  split
  · rename_i h
    have hd : ρ.dim = 1 := ρ.urep.dim_rep.symm.trans
      ((ρ.trivial_iff.mp h).symm.dim.trans FRep.dim_one)
    simp [hd]
  · simp

end ArithmeticIntersections

end OAI.NumberTheory.Langlands
