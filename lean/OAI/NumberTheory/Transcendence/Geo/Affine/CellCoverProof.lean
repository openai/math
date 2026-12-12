module

public import OAI.NumberTheory.Transcendence.Geo.Affine.CellCover
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BettiSpec
import OAI.NumberTheory.Transcendence.Geo.Affine.Skeleton

/-! # The reduction via a low skeleton
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell Refine

local notation "pull'[" s "]" => Cell.pullS (SFT.anFunctor (Sp.pt s)) ℚ

/-- Test thinness after precomposing with arbitrary maps into the source. -/
private lemma thin [SmoothAffineResolution] (h : ThinPull)
    {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ) (n : ℤ)
    {X A : Cell (SchFT K)} (f : X ⟶ A)
    (hs : ∀ i, Smooth (A.X i).π) (ha : ∀ i, IsAffine (A.X i).X)
    (ht : ∀ (D : Cell (SchFT K)) (r : D ⟶ X) i j,
      ∃ (B : SchFT K) (u : D.X i ⟶ℤ B) (v : B ⟶ A.X j),
      (r ≫ f).f i j = ZArrow.comp u (FreeAbelianGroup.of v) ∧
      (A.X j).X.Low (Set.range v.hom) (n - A.deg j - 1)) :
    pull'[s] n f = 0 := by
  obtain ⟨D, r, ha', hs', hr⟩ := SmoothAffineResolution.resolve X n
  have inj : Function.Injective (pull'[s] n r) := (hr _ ℚ n le_rfl).1
  ext x
  apply inj
  rw [LinearMap.zero_apply, map_zero, ← pullS_comp_apply, h s n _ hs' ha' hs ha (ht D r)]
  rfl

theorem CellCover.assemblyStep :
    SmoothAffineResolution → Detection → ThinPull → CellCover := by
  intro _ detect van K _ _ _ s Z n
  obtain ⟨A, g, ha, hs, hg⟩ := SmoothAffineResolution.resolve Z n
  obtain ⟨t, ht, d⟩ := detect s A n
  obtain ⟨X,Y,hx,hy,hxt,hxl,hyl,hc⟩ := exists_skeleton ht
  refine ⟨X.cell, X.incl ≫ g, Y, ?_, hy, ?_, ?_, ?_, hc⟩
  · exact fun i => isAffine_of_isAffineHom (X.f i).hom
  · rw [pullS_comp]
    have inj : Function.Injective (pull'[s] n g) := (hg _ ℚ n le_rfl).1
    exact (d X hx hxt).comp inj
  · intro m hm
    have v : pull'[s] m X.incl = 0 := by
      refine thin van s m _ hs ha fun D r i j =>
        ⟨_, r.f i j, X.f j, X.comp_incl_f r i j, (hxl j).mono (by omega)⟩
    rw [pullS_comp, v, LinearMap.zero_comp]
  · have v : pull'[s] n (Y.incl ≫ X.incl) = 0 := by
      refine thin van s n _ hs ha fun D r i j =>
        ⟨_, r.f i j, Y.f j ≫ X.f j, ?_, hyl j⟩
      rw [← Category.assoc, X.comp_incl_f, Y.comp_incl_f, ZArrow.assoc, ZArrow.of_comp_of]
    rw [← Category.assoc, pullS_comp, v, LinearMap.zero_comp]

theorem CellLow.assemblyStep : SmoothAffineResolution → CellCover → CellLow := by
  intro _ cover K _ _ _ s Z n
  obtain ⟨X,f,_,_,_,hi,hv,_⟩ := cover s Z n
  obtain ⟨A,g,ha,hs,hg⟩ := SmoothAffineResolution.resolve X n
  refine ⟨A,g ≫ f,hs,ha,?_,?_⟩
  · rw [pullS_comp]
    have inj : Function.Injective (pull'[s] n g) := (hg _ ℚ n le_rfl).1
    exact inj.comp hi
  · intro m hm
    rw [pullS_comp, hv m hm, LinearMap.comp_zero]

end OAI.NumberTheory.Transcendence.TopAffine
