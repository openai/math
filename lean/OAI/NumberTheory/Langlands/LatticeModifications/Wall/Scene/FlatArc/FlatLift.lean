module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Flat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionBounds.JetLift

/-!
# Flat path lifting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open Shape

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F} {C' : Scene S F}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

lemma FlatArc.lift_jet [MotionAPI] [JetLiftAPI] {δ : ℝ} (x : C.FlatArc A) (hδ : 0 < δ)
    {m : ℕ∞} {j : S.Matrices ((F.perf A).MerJet m)}
    (hj : Matrices.JetAgrees _ j (x.path.tune.jet m) δ)
    {z : A →ₐ[F.K] F.K} {u : C'.Tune F.osc} (hu : (x.evalTune z).mer.Agrees u.mer δ)
    (he : Matrices.map ((F.eval z).merJet m) j = u.mer.jet m) :
    ∃ y : C'.FlatArc A, x.path.Shadows y.path δ ∧ y.path.tune.jet m = j ∧ y.evalTune z = u := by
  obtain ⟨c,hc⟩ := MotionAPI.bounds S
  rw [← FlatArc.evalTune_path] at hu
  obtain ⟨p,hp,h,h'⟩ := hc.lift hδ (by simp) x.tune.size_mer hj hu he
  obtain ⟨y,rfl⟩ := FlatArc.of_agrees hδ hp.agrees z
  rw [FlatArc.evalTune_path] at h'
  exact ⟨y,hp,h,Tune.mer_injective h'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
