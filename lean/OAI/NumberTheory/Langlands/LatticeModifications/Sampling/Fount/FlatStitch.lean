module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.StitchNear
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Fount

/-! # Flat arcs with prescribed raw coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Filter _root_.CategoryTheory Wall AG Space

variable {R : Roster} {F : FieldOver R.toGround} (P : Fount F)
variable {S : Shape R} {C : Scene S F}

namespace Fount

abbrev cup := P.Q.poolBall

abbrev taste (z : P.Spot) : P.cup ⟶ F.ring := (F.eval z).poolBallMap
abbrev pour : F.ring ⟶ P.cup := P.Q.incl.poolBallMap
abbrev flavor := P.Q.pnBall

lemma sip (z) : P.pour ≫ P.taste z = 𝟙 _ := by
  ext a
  exact (F.eval z).app.commutes _

open Shape Topology

lemma stitch_arc {l : ℕ} (h : 0 < (l : ℕ∞)) (x : C.Framed) (y : S.atlas l P.cup)
    (center : (S.atlas l).map (P.taste P.z) y = (S.forget le_top).app x.pilot.data)
    (k : ∀ i : S.camera l, P.flavor
      (S.pixel i y - P.pour (S.pixel i ((S.forget le_top).app x.pilot.data))) < 1) :
    ∃ a : C.FlatArc P.A, a.eval P.z = x ∧ ∀ z : P.Spot,
      (a.eval z).pilot.data = Shape.stitch h x.pilot.data ((S.atlas l).map (P.taste z) y) := by
  let x' := (S.atlas ⊤).map P.pour x.pilot.data
  let e := stitch h x' y
  have eq (z) : Matrices.map (F.eval z).w (S.full e) =
      S.full (stitch h x.pilot.data ((S.atlas _).map (P.taste z) y)) := by
    have m : (S.atlas ⊤).map (P.taste z) x' = x.pilot.data := by
      unfold x'; rw [← (S.atlas _).map_comp,P.sip]
      exact (S.atlas _).map_id _
    exact (S.full_map (P.taste z) e).symm.trans (by unfold e; rw [map_stitch,m])
  have t : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i : S.camera l,
      P.flavor (S.pixel i y - S.pixel i ((S.forget le_top).app x')) ≤ Real.exp (-δ) :=
    eventually_all.mpr fun i =>
      continuous_id'.neg.rexp.continuousWithinAt.eventually (le_mem_nhds (by
        simpa [x',(S.forget _).naturality,pixel_map] using k i))
  obtain ⟨δ,k',p⟩ := (t.and self_mem_nhdsWithin).exists
  change 0 < δ at p
  have near := stitch_near h x' y p k'
  let a₀ : C.FlatArc P.A := .const x
  have : S.full x' = a₀.tune.data := by
    unfold x'; rw [full_map,x.pilot_full]
    rfl
  rw [this] at near
  have : 0 < R.p := Nat.Prime.pos Fact.out
  obtain ⟨a,_,ae,ce⟩ := a₀.lift_through (by positivity) near P.z (.ofFramed x)
    (by simp [a₀]) ((eq _).trans (by rw [center,stitch_forget,x.pilot_full]; rfl))
  refine ⟨a,by rw [Scene.FlatArc.eval,ce]; rfl,fun z => S.full_bijective.injective ?_⟩
  rw [Scene.Framed.pilot_full,←eq]
  change Matrices.map (F.eval z).w a.tune.data = _
  rw [ae]

end Fount
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
