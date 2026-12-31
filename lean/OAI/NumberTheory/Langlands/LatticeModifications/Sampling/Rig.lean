module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Fount
public import OAI.AlgebraicGeometry.Langlands.Berk.BoxCurve
import OAI.AlgebraicGeometry.Langlands.Berk.FinitePush

/-! # Pointed boxes and comparison through a cover -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AlgebraicGeometry.Langlands.Berk Wall

variable {G : Ground} {F : FieldOver G}

/-- A pointed box. -/
structure Rig (F : FieldOver G) (b : BLine.Box F.K) (k : F.K) extends Fount F where
  t : A
  box : BoxModel F.K t b
  eq : z t = k

namespace Rig

variable {b : BLine.Box F.K} {k : F.K}

lemma obtain (h : BLine.pt k ∈ b.set) : Nonempty (Rig F b k) := by
  obtain ⟨A,t,m,c⟩ := exists_box_curve b
  exact ⟨⟨A,c,m.point k⟩,t,m,m.point_apply h⟩

variable (J : Rig F b k)

lemma hit (z : J.Spot) : BLine.pt (z J.t) ∈ b.set := by
  rw [←line_pt]
  exact J.box.mem _

include J

lemma mem : BLine.pt k ∈ b.set := by simpa [J.eq] using J.hit J.z


lemma push_box {I : Fount F} (f : J.Cover I)
    (u : I.Spot → ℝ) (bdd : BddAbove (Set.range u))
    (psh : WPSHOn (inner F.K I.A) u) :
    ∃ v, BLine.WPSHOn (interior b.set) v ∧ u I.z ≤ v k ∧
      ∀ x, BLine.pt x ∈ b.set → ∀ a < v x, ∃ z : I.Spot, z (f.map J.t) = x ∧ a < u z := by
  refine ⟨_,J.box.wpsh (psh.push_finite f.map f.finite f.inj J.box.covered_inner),?_,?_⟩
  · refine le_csSup (bdd.mono ?_) ⟨I.z,?_,rfl⟩
    · rintro _ ⟨z,_,rfl⟩; exact Set.mem_range_self _
    · rw [Set.mem_ofPred,f.over]; exact J.box.coord_injective (J.eq.trans (J.box.point_apply J.mem).symm)
  intro x h a lt
  obtain ⟨y,hy⟩ := (fullFibers_finite f.map f.finite f.inj).surj (pt (J.box.point x))
  obtain ⟨w,rfl⟩ := pt_of_map_finite _ f.finite hy
  obtain ⟨_,⟨z,e,rfl⟩,l⟩ := exists_lt_of_lt_csSup (b := a) (by exact ⟨_,w,pt_injective hy,rfl⟩) lt
  exact ⟨z,(DFunLike.congr_fun e _).trans (J.box.point_apply h),l⟩

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
