module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Aloft
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Haven.Sat
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Soar.Fair.Tranquil
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Incline
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Lobby

/-! S flight through moon proxy. -/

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

variable (Ω : M) {l : Aglet I} (e : h.Moon l)
variable {D E : Unit → ℕ} {a : Lab.Stencil Unit t.fx} {b : Lab.Stencil Unit t.fy}
variable {j : LensDial (viewX h h' k) D a} {u : LensDial (viewY h h' k) E b}
variable (w : Drum (c := airL f) j u) (g : Fair (c := airL f) j u)

include e in
theorem pitchS {v i}
    (h : Spot (x := home H Ω l) (y := home H' Ω (nextMoon f l))
      (axleX f) j.src.pencil j.tgt.pencil v i) :
    Pitch (airL f) v.val (j.src.pencil.f.obj i) (j.tgt.pencil.f.obj i) (home H Ω l).sat0 :=
  pitch_bill (c := airL f) j i ((home H Ω l).on h.1)
    ((home H' Ω (nextMoon f l)).on h.2) ((home H Ω l).proxy_grow e)

abbrev pillarSat :
    Pillar (x := home H Ω l) (y := home H' Ω (nextMoon f l))
      (u := Soar.flute (c := airL f) j u) (u' := Soar.flute' (c := airL f) j u)
      w.play.gate (axleX f) (quill H Ω l j.src) (quill H' Ω (nextMoon f l) j.tgt)
      (home H Ω l).proxy (home H' Ω (nextMoon f l)).proxy where
  pulse {v i} h := Soar.ring (p := j.src.pencil.f.obj i) (q := j.tgt.pencil.f.obj i)
    (s := v.val) (v := (home H Ω l).sat0) w g (w.z.tick i) (pitchS (j := j) f Ω e h)
  wire {v v'} e' i h k := rings_wire (p := j.src.pencil.f.obj i) (q := j.tgt.pencil.f.obj i)
    (s := v.val) (t := v'.val) (v := (home H Ω l).sat0) w g rfl (w.z.tick i)
    (pitchS (j := j) f Ω e h) (pitchS (j := j) f Ω e k)
    e'.shoot ((axleX f).bend.peg e').shoot ((axleX f).bend.num e').shoot
    (Blade.sold (beamX f).leg.emits.admits e')
    ((home H Ω l).branch_spin ((axleX f).map.map e') (j.src.pencil.f.obj i))
    ((home H' Ω (nextMoon f l)).branch_spin ((axleX f).bend.peg e') (j.tgt.pencil.f.obj i))
    ((home H' Ω (nextMoon f l)).branch_spin ((axleX f).bend.num e') (j.tgt.pencil.f.obj i))
  horiz {v} i i' e' p p' := rings_arch
    (p := j.src.pencil.f.obj i) (q := j.tgt.pencil.f.obj i)
    (p' := j.src.pencil.f.obj i') (q' := j.tgt.pencil.f.obj i')
    (s := v.val) (v := (home H Ω l).sat0) w g rfl (w.z.tick i) (w.z.tick i')
    (pitchS (j := j) f Ω e p) (pitchS (j := j) f Ω e p')
    ((home H Ω l).mx (hop h j.src e')) ((home H' Ω (nextMoon f l)).mx (hop h' j.tgt e'))
    (w.z.trades e')
    ((home H Ω l).curve_spin ((axleX f).map.obj v) (hop h j.src e'))
    ((home H' Ω (nextMoon f l)).curve_spin ((axleX f).bend.obj v) (hop h' j.tgt e'))

include e in
theorem flyS {L} (ray : Ray t.fx s L) :
    ∃ (P : Pens h L) (P' : Pens h' L)
      (z : (car H Ω l).JourneyS (car H' Ω (nextMoon f l)) f.arr.X f.arr.Y (𝟙 _) P P'),
      False → Perch.Core.Back z.k := by
  obtain ⟨j⟩ := (beamX f).dial ray.ok
  obtain ⟨_,y⟩ := (DaylightLaw.lighted H Ω).rayY
  obtain ⟨u⟩ := (beamY f).dial y.ok
  obtain ⟨w⟩ := drum (c := airL f) (j := j) (l := u) (soundL H) (soundL H')
  let leg := (beamY f).leg
  obtain ⟨z,_⟩ := PipeLaw.music leg u w.transmit w.kite w.kite' H.valid.gy H'.valid.gy
    (DaylightLaw.sunny y.white) w.kite_ok w.kite'_ok leg.allows
    (visa_ok h.ey U t.fy m true) (visa_ok h'.ey V t.fy n true)
  have g := fairL f y.white j u
  obtain ⟨m₀⟩ := (home H Ω l).nudge_proxyS (r := rigL H) e g.calm
  obtain ⟨m₁⟩ := (home H' Ω _).nudge_proxyS (r := rigL H') (moon f e) g.calm'
  exact ⟨j.src.pencil,j.tgt.pencil,
    shoreS (x := home H Ω l) (y := home H' Ω _)
      z.duet e (moon f e) g.reg g.reg'
      (fun v => (DaylightLaw.lighted H Ω).highX l ray.white _ (h.node v))
      (fun v => (DaylightLaw.lighted H' Ω).highX _ ray.white _ (h'.node v))
      _ ((pillarSat f Ω e w g).shift m₀ m₁),
    False.elim⟩
