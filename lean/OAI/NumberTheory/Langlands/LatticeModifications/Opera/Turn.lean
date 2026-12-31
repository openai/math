module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Cue
public import OAI.NumberTheory.Langlands.LatticeModifications.SwingRotate

/-!
# Rotation setting

Use also `Rotate.includes` and `Rotate.ahead`. The settings are given
in terms of the rotor `r.rotor h`, where r is a quake rotation:
the last named leg moves to first and receives a Frobenius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Opera

open FieldSetup Scope.Quake
open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p}

open Polynomial

def pinPrime (p : Nat.Primes) : ℕ+ := ⟨_, p.property.pos⟩

namespace Pin

abbrev Fits (P : Pin l) (s : Sunset l) (z) :=
  lockAt l.field z s.t P.q P.N

def spin (P : Pin l) : Pin l where
  q := P.q ^ p.val
  vanish := by rw [eval_pow, P.vanish, zero_pow p.property.ne_zero]
  N := WithTop.map (pinPrime p * ·) P.N

lemma Fits.spin {P : Pin l} {s : Sunset l} {z}
    (e : P.Fits s z) : P.spin.Fits s (Tag.F 1 z) := by
  obtain ⟨a,e⟩ := e
  refine ⟨a ^ p.val, ?_⟩
  have h : Precision.power s.t P.spin.N = (Precision.power s.t P.N) ^ p.val := by
    unfold Pin.spin
    generalize P.N = m
    cases m with
    | top => exact (zero_pow p.property.ne_zero).symm
    | coe n => exact pow_mul' s.t p.val n.val
  rw [Tag.F_α, e, map_sub, map_natCast, zpow_one, Witt.frob_teichmuller, h,
    add_pow_char, mul_pow]
  unfold Pin.spin
  rw [map_pow]

end Pin

namespace Cue

open Classical

lemma fits_iff (u : Cue l) (q : l.Quake) :
    u.Fits q ↔ ∀ i, (u.pin i).Fits u.sunset (q.tag i) :=
  ⟨fun h => h (), fun h _ => h⟩

def twirl (u : Cue l) (z : S.Leg) : Cue l where
  sunset := u.sunset
  pin i := if i = .inl z then (u.pin i).spin else u.pin i

theorem twirl_pin (u : Cue l) (z : S.Leg) (i) :
    (u.twirl z).pin i = if i = .inl z then (u.pin i).spin else u.pin i :=
  rfl

variable {q q' : l.Quake} {z : S.Leg} (r : Rotate z q false q' false)

lemma Fits.twirl {u : Cue l} (fit : u.Fits q) (r : Rotate z q false q' false) :
    (u.twirl z).Fits q' := by
  rw [fits_iff] at fit ⊢
  intro i
  rw [twirl_pin]
  split
  · subst i
    rw [r.tag_i]
    exact (fit _).spin
  · rename_i ne
    rw [r.tag_same i ne]
    exact fit _

variable (h : q.SoundWave) (h' : q'.SoundWave)

set_option backward.isDefEq.respectTransparency.types false in
theorem twirl_match (u : Cue l) :
    (r.rotor h).Match (u.A q h) ((u.twirl z).A q' h') := by
  refine ⟨(r.rotor h).mild_last (r.last h), ?_, ?_⟩
  · intro i
    change ((u.twirl z).pin (q'.ray h' _)).q = (u.pin (q.ray h i)).q ^ _
    rw [r.ray h h', twirl_pin, Shape.Rotor.scale]
    rcases r.laps h i with ⟨e,d⟩|⟨e,d⟩
    · rw [ite_eq_left e, d, Int.toNat_one, pow_one]; rfl
    · rw [ite_eq_right e, d]; simp
  · intro i n hn
    change (u.pin (q.ray h i)).N = n at hn
    change ∃ m : ℕ+, ((u.twirl z).pin (q'.ray h' _)).N = m ∧ _
    rw [r.ray h h', twirl_pin, Shape.Rotor.scale]
    rcases r.laps h i with ⟨e,d⟩|⟨e,d⟩
    · rw [ite_eq_left e, d, Int.toNat_one, pow_one]
      exact ⟨_, congrArg (WithTop.map (pinPrime p * ·)) hn, le_rfl⟩
    · rw [ite_eq_right e, d, Int.toNat_zero, pow_zero, one_mul]
      exact ⟨_, hn, le_rfl⟩

/-- Jog gate. Includes `v = u.twirl z` and for instance two cues
all-one precision and zero polynomial (match when both shallow). -/
theorem turn {u v : Cue l} (f : u.Fits q) (f' : v.Fits q') (sun : u.t = v.t)
    {x : q'.Pair} {y : q.Pair} (e : (Jog.ccw false false z).Rel x y) :
    (r.rotor h).Responds id (v.call q' h' x) (u.call q h y) := by
  refine ⟨l.field, u.t, q.rollVenue h, q'.rollVenue h',
    Scene.costume _ (fun _ => y.string false), Scene.costume _ (fun _ => x.string false),
    (q.rise h).stone (fun _ => q.tag) (fun _ => y),
    u.stamp.active _ _ _ _ f, ?_, r.agrees h h', ?_, ?_, rfl⟩
  · rw [sun]
    exact v.stamp.active _ _ _ _ f'
  · erw [Scene.costume_strings, Scene.costume_strings]
    exact r.gyrates h h' e.2
  · rw [sun]
    show Ordnance.Call.mk .. = Ordnance.Call.mk ..
    congr 1
    let dd := l.setting Unit
    let := dd.action
    exact congrArg (fun a => dd.plaques.diagram (fun _ => a)) e.1

end Cue
end Opera
end OAI.NumberTheory.Langlands.LatticeModifications
