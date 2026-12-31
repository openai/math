module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonDraft
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CladGoal
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.LiftNear
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CollarRed

/-! # Lifting an anchor into frames -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
open AG Space Shape _root_.CategoryTheory Filter _root_.Topology

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

lemma badge_reached (C : Scene S F) (b : Badge S R.home) :
    ∃ x : C.Framed, x.pilot.badge = b := by
  obtain ⟨x,h,-⟩ := tether_to C (Sampling.objective b (fromBase F.ring)).toFramed
  exact ⟨x, by rw [←h.pilot, Sampling.objective_badge,← Badge.map_comp,fromBase_comp,
    fromBase_baseAlg, Badge.map_id]⟩

lemma Tune.Near.badge {x y : C.Tune F.osc} {δ}
    (h : Near (.const δ) x y) (hd : 0 < δ) :
    x.toFramed.pilot.badge = y.toFramed.pilot.badge := by
  apply Badge.score_injective
  rw [Framed.pilot_score,Framed.pilot_score]
  apply Score.ext
  · rw [Framed.residue_data,Framed.residue_data]
    funext i
    exact Profile.VertexData.ext
      (fun j => FieldOver.residueW_congr hd ((h.data i).before j))
      (FieldOver.residueW_congr hd ((h.data i).last))
  exact funext fun i => FieldOver.residueFrame_congr hd (h.close i)

lemma posed_cast (x : C.Framed) {n : ℕ} (y : S.atlas n F.ring)
    (h : (S.atlas n).map F.red y = (S.atlas n).map F.red (x.pilot.castLow n)) :
    ∃ z : C.Framed, z.pilot.badge = x.pilot.badge ∧ z.pilot.castLow n = y := by
  have e : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : S.camera n,
      ‖((S.pixel i y - S.pixel i (x.pilot.castLow n) : F.ring) : unitBall F.K)‖ ≤ Real.exp (-δ) := by
    refine eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds ?_
    have : Continuous fun δ => Real.exp (-δ) := by fun_prop
    apply (this.tendsto 0)
    apply le_mem_nhds
    rw [neg_zero,Real.exp_zero,← F.residue_eq_zero,map_sub]
    exact sub_eq_zero.mpr ((S.pixel_map i F.red y).symm.trans (by rw [h,S.pixel_map]; rfl))
  obtain ⟨δ,hδ,d⟩ := (eventually_mem_nhdsWithin.and e).exists
  change 0 < δ at hδ
  obtain ⟨b,rfl,m⟩ := Shape.lift_near F.osc (x := x.pilot.data) (y := y) hδ d
  have hp : 0 < R.p := Nat.Prime.pos Fact.out
  have g : 0 < δ/R.p^n := by positivity
  rw [x.pilot_full] at m
  obtain ⟨h,k⟩ := Tune.move_spec (x := Tune.ofFramed x) (.const g) m
  refine ⟨_,(h.badge g).symm,congrArg _ ?_⟩
  exact S.full_bijective.1 ((Framed.pilot_full _).trans k)

lemma posed (C : Scene S F) (b : Badge S R.home) {n : ℕ} (y : S.atlas n F.ring)
    (h : (S.atlas n).map F.red y = b.low n) :
    ∃ z : C.Framed, z.pilot.badge = b ∧ z.pilot.castLow n = y := by
  obtain ⟨x,rfl⟩ := badge_reached C b
  exact posed_cast x y (by rw [Pilot.castLow,← (S.forget _).naturality,Pilot.red,h]; rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
