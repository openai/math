module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot

/-!
# Lifting a badge to its residual frame

This explicit frame realizing the radio also remembers the badge marking,
not just the reduction of the atlas data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R}


namespace Badge
open _root_.OAI.NumberTheory.Langlands.Witt
variable (b : Badge S R.home) (F : FieldOver R.toGround)

def castle : (Scene.residual S F).Framed :=
  fun i => (b.score i).map (F.radioHom _)

lemma castle_strings : (b.castle F).strings = b.coast.radio F :=
  funext fun _ => Tags.Framed.map_string ..

lemma castle_data :
    (b.castle F).pilot.data = (S.atlas ⊤).map (fromBase F.ring) b.data := by
  apply S.full_bijective.1
  rw [Scene.Framed.pilot_full,S.full_map]
  rfl

lemma castle_badge : (b.castle F).pilot.badge = b := by
  refine Badge.ext ?_ (funext fun i => ?_)
  · rw [← Pilot.red, castle_data,← Space.map_comp,fromBase_comp]
    exact (S.atlas ⊤).map_id _
  rw [Scene.Framed.pilot_g]
  have e : F.residueFrame.comp (F.radioHom (S.profile i)).ambient = RingHom.id _ := by
    refine RingHom.ext fun x => ?_
    change F.residueFrame (Frame.of (Laurent.map (algebraMap R.k _) x)) = _
    rw [F.residueFrame_of,← RingHom.comp_apply,← Laurent.map_comp,
      show F.residue.toRingHom.comp (algebraMap R.k _) = RingHom.id _
        from RingHom.ext (fun z => F.residue.commutes z),
      Laurent.map_id]
  exact congrArg (fun f => Gauge.map f (b.g i)) e
end Badge

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
