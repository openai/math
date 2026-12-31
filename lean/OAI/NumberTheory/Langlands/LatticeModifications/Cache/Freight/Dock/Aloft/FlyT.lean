module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Aloft
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven.Sat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Soar.Fair.Tranquil
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Incline
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Loading

/-! T flight through moon proxy. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas Gear Stereo
open _root_.CategoryTheory
namespace Dock

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records} {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {r : Recipe U (x.lamp m) M}
  {H : h.Listed p s σ r}

variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
  {n : T.Records} {h' : Perch y V t.fx t.fy n}
  {q : y.Buttons} {r' : Recipe V (y.lamp n) M}
  {H' : h'.Listed q s σ r'}
  {π : U.Branch V} {k : Shift x π y}

open scoped Stores
open Soar Haven
namespace Aloft
variable (f : Fly H H' k) [Stores]

variable (Ω : M) {l : Aglet I}
variable {E : Unit → ℕ} {b : Lab.Stencil Unit t.fx}
variable {ι : Type} [Fintype ι] {D : ι → ℕ} {a : Lab.Stencil ι t.fy}
variable {j : LensDial (viewY h h' k) D a} {u : LensDial (viewZ h h' k) E b}
variable (w : Drum (c := airR f) j u) (g : Fair (c := airR f) j u)
variable (i : Probe.Line ℚ D) (z : Load H Ω l (j.src.pencil.f.obj i))
  (z' : Load H' Ω (nextMoon f l) (j.tgt.pencil.f.obj i))

include z z' in
theorem pitchT (v : (axleX f).J.Obj) :
    Pitch (airR f) (home H Ω l).sat0 (j.src.pencil.f.obj i) (j.tgt.pencil.f.obj i) v.val :=
  pitch_bill (c := airR f) j i
    ⟨(home H Ω l).proxy_grow z.moon,z.hot⟩
    ⟨(home H' Ω (nextMoon f l)).proxy_grow z'.moon,z'.hot⟩ v.2

abbrev columnSat :
    Column (x := home H Ω l) (y := home H' Ω (nextMoon f l))
      (u := Soar.flute (c := airR f) j u) (u' := Soar.flute' (c := airR f) j u)
      w.play.gate (axleX f)
      (home H Ω l).proxy (j.src.pencil.f.obj i)
      (home H' Ω (nextMoon f l)).proxy (j.tgt.pencil.f.obj i) where
  pulse v := Soar.ring (p := j.src.pencil.f.obj i) (q := j.tgt.pencil.f.obj i)
    (v := v.val) (s := (home H Ω l).sat0) w g (w.z.tick i)
    (pitchT f Ω (j := j) i z z' v)
  wire {v v'} e := rings_run (p := j.src.pencil.f.obj i) (q := j.tgt.pencil.f.obj i)
    (v := v.val) (u := v'.val) (s := (home H Ω l).sat0) w g rfl (w.z.tick i)
    (pitchT f Ω (j := j) i z z' v) (pitchT f Ω (j := j) i z z' v')
    e.shoot ((axleX f).bend.peg e).shoot ((axleX f).bend.num e).shoot
    (Blade.sold (beamX f).leg.emits.admits e)
    ((home H Ω l).can_run ((axleX f).map.map e))
    ((home H' Ω (nextMoon f l)).can_run ((axleX f).bend.peg e))
    ((home H' Ω (nextMoon f l)).can_run ((axleX f).bend.num e))

theorem flyT (e : h.Moon l) {ν} (w : t.fy.supports ν)
    (i : Open σ.right (l.width + ν)) :
    ∃ P P', Load H Ω l P ∧ Load H' Ω (nextMoon f l) P' ∧
      width h P = ν ∧ width h' P' = ν ∧
      Nonempty ((car H Ω l).JourneyT (car H' Ω (nextMoon f l)) f.arr.X
        (bridge h ≫ f.arr.Z) (bridge h') P P') := by
  obtain ⟨j⟩ := (beamY f).dial (Face.daylot_ok le_rfl)
  obtain ⟨p,hp⟩ := loaded H j.src.pencil Ω e w i
  obtain ⟨q,hq⟩ := loaded H' j.tgt.pencil Ω (moon f e) w i
  obtain ⟨_,x⟩ := (DaylightLaw.lighted H Ω).rayX
  obtain ⟨u⟩ := (beamZ f).dial x.ok
  obtain ⟨w⟩ := drum (c := airR f) (j := j) (l := u) (soundR H) (soundR H')
  let leg := (beamZ f).leg
  obtain ⟨z,_⟩ := PipeLaw.music leg u w.transmit w.kite w.kite' H.valid.gz H'.valid.gz
    (DaylightLaw.sunny x.white) w.kite_ok w.kite'_ok leg.allows
    (visa_ok h.ez U t.fx m true) (visa_ok h'.ez V t.fx n true)
  obtain ⟨z'⟩ := incline H H' x.white z
  have g := fairR f x.white j u
  obtain ⟨m₀⟩ := (home H Ω l).nudge_proxyT (r := rigR H) e g.calm p.hot
  obtain ⟨m₁⟩ := (home H' Ω _).nudge_proxyT (r := rigR H') (moon f e) g.calm' q.hot
  exact ⟨_,_,p,q,hp,hq,⟨shoreT (x := home H Ω l) (y := home H' Ω _)
    z'.duet g.reg g.reg' _
    ((columnSat f Ω w g (Probe.bundle _ (fun c => ν c)) p q).shift m₀ m₁)⟩⟩
