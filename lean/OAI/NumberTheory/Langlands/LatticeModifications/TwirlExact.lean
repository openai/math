module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Turn
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab

/-!
Exact matches of ordnance under arithmetic rotation with twirled
cue, and of dials with same palette.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall FieldSetup Scope.Quake Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

variable {l : S.Scope p}
  {q q' : l.Quake} {z : S.Leg} (r : Rotate z q false q' false)
  (h : q.SoundWave) (h' : q'.SoundWave)

private lemma ord_ext {R : Roster} {S : Shape R} {a b : Ordnance S} :
    a.D = b.D → a.T = b.T → a.N = b.N → a.floor = b.floor → a.depth = b.depth → a = b := by
  cases a; cases b
  rintro rfl rfl rfl rfl rfl
  rfl

namespace Opera.Cue

set_option backward.isDefEq.respectTransparency.types false in
theorem twirl_turn (u : Cue l) :
    (r.rotor h).turn (u.A q h) = ((u.twirl z).A q' h') := by
  refine ord_ext rfl (Trait.ext ?_) ?_ rfl rfl
  · funext j
    obtain ⟨i, rfl⟩ := (r.rotor h).panel.surjective j
    rw [Shape.Rotor.turn_q, (u.twirl_match r h h').q]
  · funext j
    obtain ⟨i, rfl⟩ := (r.rotor h).panel.surjective j
    rw [Shape.Rotor.turn_n]
    change Option.map _ (u.pin (q.ray h i)).N = ((u.twirl z).pin (q'.ray h' _)).N
    rw [r.ray h h', twirl_pin, Shape.Rotor.scale]
    rcases r.laps h i with ⟨e, d⟩ | ⟨e, d⟩
    · rw [ite_eq_left e, d, Int.toNat_one, pow_one]; rfl
    · rw [ite_eq_right e, d, Int.toNat_zero, pow_zero]
      simp

end Opera.Cue

private lemma dial_ext {R : Roster} {S : Shape R} {σ : Type} {a b : Wall.Dial S σ} :
    a.width = b.width → a = b := by cases a; cases b; rintro rfl; rfl

theorem FieldSetup.Scope.Quake.Rotate.dial_eq {f : Face} {a c : Schedule S.clock}
    (e : ∀ i ∈ f, Jog.shift p z (a.color i) (c.color i)) :
    (r.rotor h).dial (q.wheelDial h f a) = q'.wheelDial h' f c := by
  refine Eq.trans ?_ ((r.rotor h).dial_right (q'.wheelDial h' f c))
  apply congrArg (r.rotor h).dial
  apply dial_ext
  apply LinearMap.ext
  intro x
  have e' := (r.includes h h' (g := f) (f := f) (fun _ hi => hi) e).equals x
  rwa [Face.rx_extendTo, Face.extendTo_self, LinearMap.id_apply] at e'

end OAI.NumberTheory.Langlands.LatticeModifications
