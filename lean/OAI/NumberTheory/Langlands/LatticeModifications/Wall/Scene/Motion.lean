module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail
public import OAI.NumberTheory.Langlands.LatticeModifications.MerThrough

/-!
# Consequences and convenience forms of the motion interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F} {C' C'' : Scene S F}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

lemma tagsNear_iff_mer (δ) :
    C.TagsNear C' δ ↔ ∀ i, ‖(C.tag i).mer - (C'.tag i).mer‖ ≤ Real.exp (-δ) := by
  simp_rw [TagsNear, Tags.mem_integralDepth_iff_mer, map_sub]; rfl

lemma MerTune.Agrees.tagsNear {x : C.MerTune Q} {y : C'.MerTune Q} {δ}
    (h : x.Agrees y δ) : C.TagsNear C' δ := (tagsNear_iff_mer _).mpr h.tag

namespace Tune

lemma data_near_of_agrees {x : C.Tune Q} {y : C'.Tune Q} {δ}
    (h : x.mer.Agrees y.mer δ) : Matrices.Near Q (.const δ) x.data y.data :=
  fun i => ⟨fun j => (Gauge.congr_integral_iff ..).mpr (h.before i j),
    (Gauge.congr_integral_iff ..).mpr (h.last i)⟩

lemma close_congr_of_agrees {x : C.Tune Q} {y : C'.Tune Q} {δ}
    (h : x.mer.Agrees y.mer δ) (i) : Gauge.Congr (Q.depth δ) (x.close i) (y.close i) :=
  (Gauge.congr_depth_iff_mer ..).mpr (h.close i)

lemma near_of_agrees {x y : C.Tune Q} {δ} (h : x.mer.Agrees y.mer δ) : Near (.const δ) x y :=
  ⟨data_near_of_agrees h, close_congr_of_agrees h⟩

end Tune

namespace Path

variable {x : C.Path A} {y : C'.Path A} {z : C''.Path A} {δ ε : ℝ}

lemma Shadows.trans (h : x.Shadows y δ) (k : y.Shadows z δ) : x.Shadows z δ :=
  ⟨h.agrees.trans k.agrees,
    fun w => (h.crossNear w).trans (k.crossNear w),
    h.voltage.trans k.voltage,
    fun p => k.harbor (h.harbor p)⟩

lemma Shadows.mono (h : x.Shadows y δ) (le : ε ≤ δ) : x.Shadows y ε :=
  ⟨h.agrees.mono le,
    fun w => (h.crossNear w).mono (Depths.const_mono le), h.voltage, h.harbor⟩

variable [MotionAPI]

/-- Perturb a path through a nearby string, possibly across tags. -/
lemma perturb (x : C.Path A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ≥ δ, ∀ {C' : Scene S F}, C.TagsNear C' ε →
      ∀ {z w}, CrossNear (.const ε) (x.strings z) w →
      ∃ y : C'.Path A, x.Shadows y δ ∧ y.strings z = w := by
  obtain ⟨r,hr⟩ := x.tune.exists_size
  obtain ⟨c,hc⟩ := MotionAPI.bounds S
  refine ⟨δ + c*r, le_add_of_nonneg_right (mul_nonneg hc.pos.le hr.nonneg), ?_⟩
  exact fun h => hc.perturb hr hδ h

end Path
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
