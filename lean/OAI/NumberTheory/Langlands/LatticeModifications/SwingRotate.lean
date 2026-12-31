module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sunset.Tables.SwingCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RotationAPI

/-! Turns through the rotor API. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Supply AG FieldSetup Scope.Quake

variable {l : S.Scope p}

section

variable {q q' : l.Quake} {z : S.Leg}
  (r : Rotate z q false q' false) (h : q.SoundWave) (h' : q'.SoundWave)

namespace FieldSetup.Scope.Quake

abbrev rollVenue (q : l.Quake) (h : q.SoundWave) : Scene (q.form h) l.field :=
  (q.rise h).scene (q.rise h).base (fun _ => q.tag)

lemma Rotate.agrees : (r.rotor h).Agrees (q.rollVenue h) (q'.rollVenue h') := by
  intro i
  change (q'.tag (q'.ray h' _)).α = _
  rw [r.ray h h', r.twist h]
  rfl

open QuakeShape

lemma Rotate.gyrates {x : q.String false} {y : q'.String false}
    (w : Rolls z x y) :
    (r.rotor h).Gyrates (C := q.rollVenue h) (D := q'.rollVenue h') (fun _ => x) (fun _ => y) where
  steady _ i hi := by
    have ne : (q.arr false).legEquiv i ≠ z := by
      change lap _ _ _ _ = _ at hi
      simpa [lap] using hi
    have e := w.post_leg _ ne
    unfold outlet at e
    rw [Equiv.symm_apply_apply] at e
    exact e
  step _ i hi := by
    have eq : (q.arr false).legEquiv i = z := by
      change lap _ _ _ _ = _ at hi
      simpa [lap] using hi
    subst z
    have e := w.post_i
    unfold outlet at e
    rw [Equiv.symm_apply_apply] at e
    exact e
  empty _ e := (r.shape.pos.ne' e).elim
  aux _ := funext w.aux

theorem Rotate.includes {f g : Face} {a c : Schedule S.clock}
    (sub : g ⊆ f) (e : ∀ i ∈ g, Jog.shift p z (a.color i) (c.color i)) :
    ((r.rotor h).symm.dial (q'.wheelDial h' g c)).Includes (q.wheelDial h f a)
      (g.extendTo f) :=
  ⟨rxExtend_nonneg, fun _ => rxExtend_lit sub, r.width _ _ h h' sub e⟩

end FieldSetup.Scope.Quake

theorem Sunset.Tables.Enamel.rotor_responds
    {s : Sunset l} {b : s.Tables} {C : Census} (hb : b.Enamel C)
    (fit : s.Fits q) (x : q'.Pair) (y : q.Pair) (w : (Jog.ccw false false z).Rel x y) :
    (r.rotor h).Responds id ((b.table q' h').call x) ((b.table q h).call y) := by
  rw [hb.call, hb.call]
  refine ⟨l.field, s.t, q.rollVenue h, q'.rollVenue h',
    Scene.costume _ (fun _ => y.string false), Scene.costume _ (fun _ => x.string false),
    (q.rise h).stone (fun _ => q.tag) (fun _ => y),
    fit.active h, (r.fits fit).active h', r.agrees h h', ?_, ?_, rfl⟩
  · erw [Scene.costume_strings, Scene.costume_strings]
    exact r.gyrates h h' w.2
  · show Ordnance.Call.mk .. = Ordnance.Call.mk ..
    congr 1
    let dd := l.setting Unit
    let := dd.action
    exact congrArg (fun a => dd.plaques.diagram (fun _ => a)) w.1

end


namespace Sunset.Tables.Enamel

variable {s : Sunset l} {b : s.Tables} {C : Census}
  (hb : b.Enamel C) (por : (l.setting Unit).Portrait)
variable [BM (Space l.ground.k)] [WTProgram (l.roster Unit)] [WTRotationAPI (l.roster Unit)]

include hb por

theorem turns : b.Turns := by
  intro q q' h h' z f g a c r fit ho ho' sub eq hd hd'
  refine ⟨(r.rotor h).Responds id, ?_, ?_⟩
  · exact fun x y => hb.rotor_responds r h h' fit x y
  · intro m e u v eu ev j k
    exact WTRotationAPI.tilt (r.rotor h) (s.ord q h) (s.ord q' h')
      (hb.wtReady por q h fit (.inl ho)) (hb.wtReady por q' h' (r.fits fit) (.inl ho'))
      (r.match_ord h h' fit) hd hd' (r.includes h h' sub eq)
      () _ _ (r.ahead h e ()) j k

end Sunset.Tables.Enamel
end OAI.NumberTheory.Langlands.LatticeModifications
