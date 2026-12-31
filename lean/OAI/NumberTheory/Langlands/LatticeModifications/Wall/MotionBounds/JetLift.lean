module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.JetAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.SizeStable

/-!
# Path lifting through a given point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C C' : Scene S F}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

theorem MotionBounds.lift [JetLiftAPI] {c} (hc : MotionBounds S c)
    {r δ ε : ℝ} (hδ : 0 < δ) (hε : δ + (3 + 2*c)*r ≤ ε)
    {x : C.Path A} (hx : x.tune.Size r)
    {m : ℕ∞} {j : S.Matrices ((F.perf A).MerJet m)}
    (hj : Matrices.JetAgrees _ j (x.tune.jet m) ε)
    {z : A →ₐ[F.K] F.K} {u : C'.MerTune F.osc} (hu : (x.evalTune z).Agrees u ε)
    (he : Matrices.map ((F.eval z).merJet m) j = u.jet m) :
    ∃ y : C'.Path A, x.Shadows y δ ∧ y.tune.jet m = j ∧ y.evalTune z = u := by
  let d := δ + (1+c)*r
  have hr := hx.nonneg
  have hcr := mul_nonneg hc.pos.le hr
  have hd : r < d := by dsimp [d]; linarith
  have hd' : d + c*r ≤ ε - 2*r := by dsimp [d]; linarith
  have hd'' : d + c*r ≤ ε := by linarith
  obtain ⟨n,hn,nj,nz⟩ := JetLiftAPI.lift hr (by linarith) hx.data hj (F.eval z)
    (v := u.data) hu.data he
  have ht := hu.tagsNear.mono hd''
  obtain ⟨v, hv, vn⟩ := (hc.solve hx hd ht (hn.mono hd')).exists
  have hds : δ + c*r ≤ d := by dsimp [d]; linarith
  obtain ⟨y,hy,rfl⟩ := hc.shadow hx hδ (hv.mono hds)
  refine ⟨y, hy, by rw [MerTune.jet, vn, nj], ?_⟩
  apply (hc.solve (hx.map (F.eval z)) hd ht (hu.mono hd'').data).unique
  · exact ⟨hv.map _, by rw [Path.evalTune, MerTune.data_map, vn, nz]⟩
  · exact ⟨hu.mono (by linarith),rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
