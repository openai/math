module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TuneNear
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot

/-!
# Pilot alignment
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Shape Gauge Profile _root_.OAI.NumberTheory.Langlands.Witt
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {δ ε : ℝ}

namespace Pilot

structure Aligned (δ : ℝ) (x y : Pilot S F) : Prop where
  badge : x.badge = y.badge
  matrices : Matrices.Near F.osc (.const δ) (S.full x.data) (S.full y.data)

namespace Aligned
variable {x y z : Pilot S F}

@[refl] lemma refl (x : Pilot S F) : Aligned δ x x := ⟨rfl,.refl _⟩

lemma symm (h : Aligned δ x y) : Aligned δ y x := ⟨h.badge.symm,h.matrices.symm⟩
lemma trans (h : Aligned δ x y) (k : Aligned δ y z) : Aligned δ x z :=
  ⟨h.badge.trans k.badge,h.matrices.trans k.matrices⟩

lemma mono (h : Aligned δ x y) (le : ε ≤ δ) : Aligned ε x y :=
  ⟨h.badge,h.matrices.mono (Depths.const_mono le)⟩

end Aligned
end Pilot

lemma FieldOver.residueFrame_map {G : Ground} (F : FieldOver G)
    {m : ℕ} {E : Type} {u v : Gauge m E F.Frame}
    (h : Congr (F.depth δ) u v) (hd : 0 < δ) :
    Gauge.map F.residueFrame u = Gauge.map F.residueFrame v := by
  rw [← congr_bot,congr_map]
  refine h.mono fun x hx => ?_
  change F.residueFrame x = 0
  rw [residueFrame,RingHom.comp_apply,red_eq_zero_depth hd hx,map_zero]

lemma FieldOver.residue_map {G : Ground} (F : FieldOver G)
    {m : ℕ} {E : Type} {u v : Gauge m E F.W}
    (h : Congr ((F.depth δ).comap (algebraMap F.W F.Frame)) u v) (hd : 0 < δ) :
    Gauge.map (WittVector.map F.residue.toRingHom) u =
      Gauge.map (WittVector.map F.residue.toRingHom) v := by
  rw [← congr_bot, congr_map]
  refine h.mono fun x hx => ?_
  change WittVector.map F.residue.toRingHom x = 0
  apply Laurent.of_injective
  rw [map_zero, ← Laurent.map_of, ← F.residueFrame_of, ← Frame.algebraMap_eq]
  rw [residueFrame,RingHom.comp_apply,red_eq_zero_depth hd hx,map_zero]


lemma Scene.Tune.Near.aligned {x y : C.Tune F.osc} (h : Near (.const δ) x y) (hd : 0 < δ) :
    Pilot.Aligned δ x.toFramed.pilot y.toFramed.pilot where
  badge := by
    apply Badge.ext
    · apply S.full_bijective.1
      rw [← Pilot.red, ← Pilot.red, S.full_map, S.full_map,
        Framed.pilot_full, Framed.pilot_full]
      funext i
      exact VertexData.ext
        (fun j => F.residue_map ((h.box i).data.before j) hd)
        (F.residue_map (h.box i).data.last hd)
    · funext i
      rw [Framed.pilot_g,Framed.pilot_g]
      exact F.residueFrame_map (h.close i) hd
  matrices := by rw [Framed.pilot_full,Framed.pilot_full]; exact h.data

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
