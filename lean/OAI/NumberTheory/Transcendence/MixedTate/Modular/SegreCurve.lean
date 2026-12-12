module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreH
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.AffineCurves
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
import OAI.NumberTheory.Transcendence.Geo.Betti.Units

/-!
# Payload of affine-curve cohomology in the Segre notation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry Cell

namespace Finish

abbrev s := algebraMap qbar ℂ

variable [HBFinite] [AffineCurves] {X Y : SchFT qbar} {i : ℤ}

lemma outside (hy : IsCurve Y) [IsAffine Y.X] (hi : i ≠ 0) (hj : i ≠ 1) :
    Subsingleton (H s (single Y) i) := by
  by_cases neg : i < 0
  · have := Betti.cohom_subsingleton_neg (A := ℂ) (X := Y.pt qfiber) neg
    exact (singleB qfiber ℂ i Y).injective.subsingleton
  have := AffineCurves.vanish hy (i := i) (by omega)
  have : Subsingleton ((single Y).HB (Sp.pt s) ℚ i) :=
    (singleB qfiber ℚ i Y).injective.subsingleton
  exact ((single Y).toBC s i).surjective.subsingleton

open Function

lemma one_inj (hy : IsCurve Y) [Nonempty X.X]
    (f : X ⟶ Y) [IsOpenImmersion f.hom] : Injective (res s 1 (singleMap f)) := by
  have a : Injective (pullB (Sp.pt s) ℚ 1 (singleMap f)) := by
    intro x y e
    apply (singleB qfiber ℚ 1 Y).injective
    apply AffineCurves.inj hy f
    rw [← singleB_pullB, ← singleB_pullB, e]
  have b : Injective (pullC s 1 (singleMap f)) :=
    TensorProduct.map_injective_of_flat_flat LinearMap.id _ injective_id a
  intro x y e
  obtain ⟨x,rfl⟩ := ((single Y).toBC s 1).surjective x
  obtain ⟨y,rfl⟩ := ((single Y).toBC s 1).surjective y
  congr 1
  apply b
  apply ((single X).toBC s 1).injective
  rw [toBC_pullC, toBC_pullC]
  exact e

lemma nonone_inj (hy : IsCurve Y) [IsAffine Y.X]
    [Nonempty (X.pt qfiber)] (f : X ⟶ Y) (hi : i ≠ 1) : Injective (res s i (singleMap f)) := by
  intro x y e
  by_cases hz : i = 0
  · subst i
    apply (singleB qfiber ℂ 0 Y).injective
    have := hy.conn
    obtain ⟨a,ha⟩ := Betti.constClass_bijective.2 (singleB qfiber ℂ 0 Y x)
    obtain ⟨b,hb⟩ := Betti.constClass_bijective.2 (singleB qfiber ℂ 0 Y y)
    rw [← ha, ← hb]
    congr 1
    apply Betti.constClass_injective (X := X.pt qfiber)
    rw [← Betti.pullH_constClass ℂ (f.an qfiber), ← Betti.pullH_constClass ℂ (f.an qfiber) b,
      ha, hb, ← singleB_pullB, ← singleB_pullB, e]
  exact (outside hy hz hi).elim _ _

lemma pair_pure (hy : IsCurve Y) [IsAffine Y.X]
    (y : SFT.base _ ⟶ Y) : Pure s 1 (pair y) := by
  intro i hi
  constructor
  intro v w
  apply injEx (exact_bd_in s (singleMap y) (sub_add_cancel i 1))
    (pure_unit s (by omega))
  have z (v) := (exact_in_res s (singleMap y) i _).mpr ⟨v,rfl⟩
  have := hy.conn
  have := Nonempty.map (Y.toBase.an qfiber) (inferInstance : Nonempty (Y.pt qfiber))
  exact nonone_inj hy y hi ((z v).trans (z w).symm)

omit [AffineCurves] in
lemma act_eq (g h : Gauge s) (A : Cell (SchFT qbar)) (i) :
    g.act A i = h.act A i ↔ act g A i = act h A i :=
  (A.toBC s i).conj.injective.eq_iff.symm

end Finish
end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
