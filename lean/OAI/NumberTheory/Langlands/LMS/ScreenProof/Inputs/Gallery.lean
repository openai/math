module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Camera.Film

/-!
# Final assembly for the screen
-/

public section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof

open EN

structure Inputs : Prop where
  warm {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}
      {S : Stage C n} (D : Axis S) : Nonempty D.Warm
  resize_preserves {C : Ac.{0}} [Tensor C] [Rows C] {B J : LMS C}
      {k : ℝ} (f : Resize (S := B) 0 k J) :
    Rack.Preserves B J (fun A => A) (fun x => f x)
  resize_gen {C : Ac.{0}} [Tensor C] [Rows C] {B J : LMS C} [B.Cone] [J.Cone]
      {k : ℝ} (f : Resize (S := B) 0 k J)
      {A} (x : B A) {t : ℝ} (ht : 0 ≤ t) :
    f (dilate t x) = dilate t (f x)

theorem Inputs.screen [HaveMax.{0,0}] [HaveHeight.{0,0}] [JTheory.{0}]
    [TitsTheory.{0}] [SyncHull] [Stage.HaveRuler.{0,0}]
    (i : Inputs) : HaveScreen where
  mkStage {_ _ _ _ _ _ _ _ _} b hn F tri {area} ha := by
    obtain ⟨P⟩ := Pre.exists_pre b hn
    obtain ⟨W⟩ := i.warm P.D
    obtain ⟨E, r⟩ := W.transverse
    obtain ⟨S, ⟨f⟩⟩ := Stage.HaveRuler.exists_ruler E.stage (√(area⁻¹))
      (Real.sqrt_pos.mpr (inv_pos.mpr ha))
    let M : Camera b F area := ⟨P, W, E, r, S, _, f,
      Real.sq_sqrt (inv_pos.mpr ha).le, ha, tri, i.resize_gen f.gen,
      fun v => i.resize_preserves (f.loc v)⟩
    exact ⟨M.S, M.anchor, rfl, fun j hj O => M.project O hj⟩

end OAI.NumberTheory.Langlands.LMS.ScreenProof
