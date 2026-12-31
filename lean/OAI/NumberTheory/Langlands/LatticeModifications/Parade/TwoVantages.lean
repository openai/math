module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Turn
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Spin
public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Vantage


/-! # Pricing rotation on matched palettes -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open FieldSetup Scope.Quake Supply
open Wall Opera

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {c : Census} {q q' : l.Quake} {h : q.SoundWave} {h' : q'.SoundWave}
  {u v : Cue l} {z : S.Leg}

theorem rotation_vantage (e : Ensemble l c)
    (r : Rotate z q false q' false) (o : q.shape.Ordinary) (o' : q'.shape.Ordinary)
    (f : u.Fits q) (f' : v.Fits q') (sun : u.t = v.t)
    (mat : (r.rotor h).Match (u.A q h) (v.A q' h'))
    {fR fL : Face} {lR lL : Col → S.clock.Color}
    (R : Spun p z fR lR fL lL)
    (vr : (surface h fR lR).Valid)
    (vl : (surface h' fL lL).Valid)
    {kR : Crown (u.diadem q h)} (okR : c.accept kR)
    {kL : Crown (v.diadem q' h')} (okL : c.accept kL) :
    let rot := r.rotor h
    let A := u.A q h
    let B : Ordnance rot.dst := v.A q' h'
    let B' := B.usingLabels A.D
    let dA : Dial (q.form h) fR := surface h fR lR
    let dB : Dial rot.dst fL := surface h' fL lL
    let tR := u.table kR
    let tL : q'.Table h' B' := v.table kL

    rot.Match A B' ∧ A.WTReady ∧ B'.WTReady ∧ dA.Valid ∧ dB.Valid ∧
    (rot.symm.dial dB).Includes dA (fL.extendTo fR) ∧

    Vantage (c.emblem l) tR fR (left lR) (A.alcove dA) ∧
    Vantage (c.emblem l) tL fL (left lL) (B'.alcove dB) ∧
    gate (.ccw false false z) tL tR (rot.Responds id) := by
  have Rv := chamber_vantage e o f okR fR lR
  have Lv := chamber_vantage e o' f' okL fL lL
  exact ⟨mat, Rv.1, Lv.1, vr, vl, r.includes h h' R.subset R.shift, Rv.2, Lv.2,
    fun _ _ p => Cue.turn r h h' f f' sun p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
