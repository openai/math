module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
import OAI.NumberTheory.Langlands.Witt.Frame.FrameLang

/-!
# Framed strings and pilots
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open _root_.OAI.NumberTheory.Langlands.Witt
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
local notation "f" => F.resEquiv.symm.toRingHom
local notation "post" => Gauge.map (n := R.n) (E := R.E) (Laurent.map (p := R.p) f)

private lemma bij : Function.Bijective post := by
  let g := Gauge.map (n := R.n) (E := R.E) (Laurent.map (p := R.p) F.resEquiv.toRingHom)
  have e : F.resEquiv.toRingHom.comp f = .id _ :=
    RingHom.ext F.resEquiv.apply_symm_apply
  have e' : (f).comp F.resEquiv.toRingHom = .id _ :=
    RingHom.ext F.resEquiv.symm_apply_apply
  have l : Function.LeftInverse g post := by
    intro x
    change Gauge.map ((Laurent.map F.resEquiv.toRingHom).comp (Laurent.map f)) x = x
    rw [← Laurent.map_comp, e, Laurent.map_id]
    rfl
  refine ⟨l.injective, fun x => ⟨g x,?_⟩⟩
  change Gauge.map ((Laurent.map f).comp (Laurent.map F.resEquiv.toRingHom)) x = x
  rw [← Laurent.map_comp, e', Laurent.map_id]
  rfl

variable (C : Scene S F)

private lemma liftPilot (p : Pilot S F) (i : R.I) :
    ∃ x : (C.tags i).Framed,
      x.data = S.full p.data i ∧ Gauge.map F.residueFrame x.close = p.badge.g i := by
  let b := (C.tags i).trip (S.full p.data i)
  obtain ⟨z,hz⟩ := (bij (F := F)).2 (p.badge.g i)
  have h : z = (S.rationalTags (resField F.K) i).F z * Gauge.map (Frame.red R.p _) b := by
    apply (bij (F := F)).1
    have hF : post ((S.rationalTags (resField F.K) i).F z) =
        (S.rationalTags R.k i).F (post z) :=
      (Tags.rationalHom _ _ _ f).F z
    rw [map_mul, hF, hz]
    change _ = _ * Gauge.map (C.residueMap i).ambient ((C.tags i).trip (S.full p.data i))

    have : S.full p.badge.data =
        Shape.Matrices.map (WittVector.map F.residue.toRingHom) (S.full p.data) := by
      rw [← p.red]; exact S.full_map ..
    rw [Tags.Hom.map_trip, residueMap_base]
    have k := (S.mark_iff ..).mp (p.badge.mark i)
    rw [this] at k
    exact k
  obtain ⟨x,e,hx⟩ := Frame.lang_exists R.σ b z h
  exact ⟨⟨_,x,e⟩,rfl,(congrArg post hx).trans hz⟩

/-- A frame over field input is equivalent to matrices plus residual badge:
the closing solution lifts uniquely from its badge. -/
theorem pilot_bijective : Function.Bijective (Framed.pilot (C := C)) := by
  constructor
  · intro x y h
    have hd : x.data = y.data := by rw [← x.pilot_full, ← y.pilot_full, h]
    funext i
    have e : (x i).data = (y i).data := congrFun hd i
    refine Tags.Framed.ext e ?_
    have k := (x i).lang
    rw [e] at k
    refine Frame.lang_unique R.σ k (y i).lang ((bij (F := F)).1 ?_)
    change Gauge.map F.residueFrame _ = Gauge.map F.residueFrame _
    rw [← x.pilot_g, ← y.pilot_g, h]
  · intro p
    choose t ht he using liftPilot C p
    let x : C.Framed := t
    have d : x.pilot.data = p.data :=
      S.full_bijective.1 (x.pilot_full.trans (funext ht))
    exact ⟨x, Pilot.ext d (Badge.ext (by rw [← p.red, ← x.pilot.red, d]) (funext he))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
