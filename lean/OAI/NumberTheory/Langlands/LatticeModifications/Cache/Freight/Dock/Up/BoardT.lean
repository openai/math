module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Up
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Incline
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Loading

/-! Board T columns. -/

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

variable (Ω : M) {l : Aglet I}

theorem lockT {P} (j : (upR b).n.valid P)
    (p : Load H Ω l P) (p' : Load H' Ω l ((upR b).n.copy j))
    (v : (axleX b).J.Obj) :
    Lock j (l.root _) v.val :=
  ⟨⟨p.moon.root,p.hot⟩,⟨p'.moon.root,p'.hot⟩,v.property⟩

abbrev column {P} (j : (upR b).n.valid P)
    (p : Load H Ω l P) (p' : Load H' Ω l ((upR b).n.copy j))
    {d : Unit → ℕ} {a} (u : InclDial h.ez U t.fx m n d a)
    (k : (upR b).Gust) (g : Fair (c := upR b) u) :
    Column (x := home H Ω l) (y := home H' Ω l)
      (u := Climb.left (c := upR b) u) (u' := Climb.right (c := upR b) u)
      (play (c := upR b) u k).gate (axleX b)
      (l.root _) P (l.root _) ((upR b).n.copy j) where
  pulse v := ring k g (lockT b Ω j p p' v)
  wire {v w} f := by
    rw [wait (e := (axleX b).bend.peg f) (x := home H' Ω l) rfl]
    exact (Pulse.move_id ..).mpr (rings_run k g rfl
      (lockT b Ω j p p' v) (lockT b Ω j p p' w) f.shoot
      ((home H Ω l).can_run f)
      ((home H' Ω l).can_run ((axleX b).bend.num f)))

theorem boardT (e : h.Moon l) {ν} (w : t.fy.supports ν)
    (i : Open σ.right (l.width + ν)) :
    ∃ P P', Load H Ω l P ∧ Load H' Ω l P' ∧
      width h P = ν ∧ width (repoint h n) P' = ν ∧
      Nonempty ((car H Ω l).JourneyT (car H' Ω l) b.arr.X
        (bridge h ≫ b.arr.Z) (bridge (repoint h n)) P P') := by
  obtain ⟨j⟩ := (trainY b).dial (Face.daylot_ok le_rfl)
  obtain ⟨p,hp⟩ := loaded H j.src.pencil Ω e w i
  obtain ⟨q,hq⟩ := loaded H' j.tgt.pencil Ω (moon b e) w i
  have v : (upR b).n.valid (pack (h := h) j.src.pencil ν) := (pack (h := repoint h n) j.tgt.pencil ν).2
  obtain ⟨_,g⟩ := (DaylightLaw.lighted H Ω).rayX
  obtain ⟨u⟩ := (trainZ b).dial g.ok
  obtain ⟨k⟩ := (readyR b).gust Stores.mill.choose_spec
  let leg := (trainZ b).leg
  obtain ⟨z,_⟩ := HornLaw.music leg u ((upR b).whistle k) H.valid.gz H'.valid.gz
    (DaylightLaw.sunny g.white) ((upR b).whistles k) leg.allows
    (visa_ok h.ez U t.fx m true) (visa_ok h.ez U t.fx n true)
  obtain ⟨z'⟩ := incline H H' g.white z
  have G := fairR b g.white u
  exact ⟨_,_,p,q,hp,hq,⟨shoreT (x := home H Ω l) (y := home H' Ω l)
    z'.duet G.reg G.reg' _ (column b Ω v p q u k G)⟩⟩
