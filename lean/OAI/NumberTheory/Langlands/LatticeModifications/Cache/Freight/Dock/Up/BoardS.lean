module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Up
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Incline
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Lobby

/-! Board S pillars. -/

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

open scoped Stores

namespace Up

variable {n : S.Records} {r' : Recipe U (x.lamp n) M}
  {H' : (repoint h n).Listed p s σ r'} (b : Board H H') [Stores]

open Haven _root_.OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Climb

variable (Ω : M) {l : Aglet I} (e : h.Moon l)
variable {d₀ : Unit → ℕ} {a₀} (j : InclDial h.ex U t.fx m n d₀ a₀)

abbrev ticket (i : Leg d₀) : (upL b).n.valid (j.src.pencil.f.obj i) :=
  (j.tgt.pencil.f.obj i).2

theorem coupon {i i'} (f : i ⟶ i') :
    Cousin (L H).st (R := (upL b).n.rev)
      ((home H Ω l).mx (hop h j.src f))
      ((home H' Ω l).mx (hop (repoint h n) j.tgt f)) where
  cover := (upL b).cover
  src := (L H).hold_packet _
  tgt := (L H).hold_packet _
  twin := (j.twin.agrees f).mono fun _ h => h ()

include e in
theorem lockS {v i} (h : Spot (x := home H Ω l) (y := home H' Ω l)
      (axleX b) j.src.pencil j.tgt.pencil v i) :
    Lock (ticket b j i) v.val (l.root _) :=
  ⟨(home H Ω l).on h.1, (home H' Ω l).on h.2, e.root⟩

variable {d : Unit → ℕ} {a} (u : InclDial h.ey U t.fy m n d a)
    (k : (upL b).Gust)

abbrev pillar (g : Fair (c := upL b) u) :
    Pillar (x := home H Ω l) (y := home H' Ω l)
      (u := Climb.left (c := upL b) u) (u' := Climb.right (c := upL b) u)
      (play (c := upL b) u k).gate (axleX b)
      (quill H Ω l j.src) (quill H' Ω l j.tgt) (l.root _) (l.root _) where
  pulse h := ring k g (lockS b Ω e j h)
  wire f i h h' := by
    rw [pause (e := (axleX b).bend.peg f) (x := home H' Ω l) rfl]
    exact (Pulse.move_id ..).mpr (rings_wire k g rfl
      (lockS b Ω e j h) (lockS b Ω e j h') f.shoot
      ((home H Ω l).branch_spin f _)
      ((home H' Ω l).branch_spin ((axleX b).bend.num f) (j.tgt.pencil.f.obj i)))
  horiz {v} _ _ f hi h' := rings_arch k g rfl
    (lockS b Ω e j hi) (lockS b Ω e j h')
    ((home H Ω l).mx (hop h j.src f))
    ((home H' Ω l).mx (hop (repoint h n) j.tgt f))
    (coupon (l := l) b Ω j f)
    ((home H Ω l).curve_spin v (hop h j.src f))
    ((home H' Ω l).curve_spin ((axleX b).bend.obj v) (hop (repoint h n) j.tgt f))

include e in
theorem boardS {D} (ray : Ray t.fx s D) :
    ∃ (P : Pens h D) (P' : Pens (repoint h n) D)
      (z : (car H Ω l).JourneyS (car H' Ω l) b.arr.X b.arr.Y (𝟙 _) P P'),
      b.Back → Perch.Core.Back z.k := by
  obtain ⟨j⟩ := (trainX b).dial ray.ok
  obtain ⟨_,y⟩ := (DaylightLaw.lighted H Ω).rayY
  obtain ⟨u⟩ := (trainY b).dial y.ok
  obtain ⟨k⟩ := (readyL b).gust Stores.mill.choose_spec
  let leg := (trainY b).leg
  obtain ⟨z,_⟩ := HornLaw.music leg u ((upL b).whistle k) H.valid.gy H'.valid.gy
    (DaylightLaw.sunny y.white) ((upL b).whistles k) leg.allows
    (visa_ok h.ey U t.fy m true) (visa_ok h.ey U t.fy n true)
  have g := fairL b y.white u
  exact ⟨j.src.pencil,j.tgt.pencil,
    shoreS (x := home H Ω l) (y := home H' Ω l)
      z.duet e (moon b e) g.reg g.reg'
      (fun v => (DaylightLaw.lighted H Ω).highX l ray.white _ (h.node v))
      (fun v => (DaylightLaw.lighted H' Ω).highX l ray.white _ ((repoint h n).node v))
      _ (pillar b Ω e j u k g),
    axleX_back b⟩
