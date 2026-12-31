module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler
public import OAI.NumberTheory.Langlands.LatticeModifications.Tender
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Needle
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Through the individual tests

Prize on any terrain station (even just the hit test) gives passing of all
finite-duration tests for any agreeing sampler.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open Supply Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {I : Type} [GenericKit.{0}]
  [VelocityKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

namespace Sampler

open CategoryTheory.Langlands

variable {σ : Sampler o.vox l y} {U : UFrame I} {t : Terrain l y}

lemma pass_of_gap {w : Sigils} {n : ℕ} {ε : ℝ} (m : σ.Match t w n (ε/2))
    {c : o.Cuts S w} (hc : Ordinary.Pass (Terrain.rects o t w n) (ε/2 * w.mass) c) :
    σ.Pass t w n ε c := by
  intro Z hZ P hp Ω H h hΩ hH hh hh' d hd
  have g : gap (o.vox.rect t w P) c ≤ ε / 2 * w.mass := by
    refine hc _ ⟨P.restrict hZ, ⟨hp.1.restrict hZ, hp.2⟩,
      t.rect_restrict o.vox w P hZ ?_⟩
    intro i hi
    have : i.1 ∈ w.forget := Finset.mem_image_of_mem Prod.fst hi
    exact Finset.mem_image_of_mem Badge.slot this
  refine (gap_triangle _ (needle o.vox t w P Ω h) _).trans ?_
  have g₁ := (m hZ P hp Ω H h hΩ hH hh hh' d hd).1
  have g₂ : gap (needle o.vox t w P Ω h) (genRed Ω c) ≤ ε / 2 * w.mass * max h 0 := by
    rw [needle_eq _ _ _ hh]
    exact (tail_gap hh _ _).trans (mul_le_mul_of_nonneg_right g (le_max_right ..))
  exact (add_le_add g₁ g₂).trans_eq (by ring)

variable {T : I → Terrain l y} {A : Badges} {z : I → Badge → ℕ}

theorem Valid.tests_of_hits (h : σ.Valid) (v : (Terrain.land T t z).Valid U A)
    {c} (hc : Ordinary.Hits U (fun i => (A.withZoom (z i)).mass)
      (fun i => Terrain.rects o (T i) (A.withZoom (z i))) c) :
    σ.Tests U T (fun i => A.withZoom (z i)) c := by
  intro n ε he
  filter_upwards [h v n _ (half_pos he), hc n _ (half_pos he)] with i m g
  exact pass_of_gap (o := o) m g

theorem Valid.tests (h : σ.Valid) (v : (Terrain.land T t z).Valid U A)
    {c} (hc : Terrain.Prize o T t U z A c) :
    σ.Tests U T (fun i => A.withZoom (z i)) c := by
  rw [Terrain.prize_iff] at hc
  exact h.tests_of_hits v hc.hits


/-- In particular one can go back to recession hits: the test criterion
really gives information in generic rank. -/
theorem Valid.tests_iff (h : σ.Valid) (v : (Terrain.land T t z).Valid U A) (c) :
    σ.Tests U T (fun i => A.withZoom (z i)) c ↔
      Ordinary.Hits U (fun i => (A.withZoom (z i)).mass)
        (fun i => Terrain.rects o (T i) (A.withZoom (z i))) c := by
  refine ⟨fun hc n ε he => ?_, h.tests_of_hits v⟩
  filter_upwards [h v n _ (half_pos he), hc n _ (half_pos he)] with i m g
  rintro _ ⟨P, hP, rfl⟩
  let w := A.withZoom (z i)
  refine le_of_tendsto (tendsto_gap_genRed _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with Ω hΩ
  let d := fun b => (w.micro b).peak * Ω
  have hd : Long w d Ω := fun _ _ => le_rfl
  have g₁ := (m (Finset.Subset.refl _) P hP Ω Ω Ω hΩ hΩ le_rfl le_rfl d hd).2
  have g₂ := g (Finset.Subset.refl _) P hP Ω Ω Ω hΩ hΩ le_rfl le_rfl d hd
  rw [needle_eq _ _ _ le_rfl, genTail_self] at g₁
  rw [div_le_iff₀ hΩ]
  refine (gap_triangle _ _ _).trans ((add_le_add g₁ g₂).trans_eq ?_)
  rw [max_eq_left hΩ.le]
  ring

end Sampler
end OAI.NumberTheory.Langlands.LatticeModifications.OZero
