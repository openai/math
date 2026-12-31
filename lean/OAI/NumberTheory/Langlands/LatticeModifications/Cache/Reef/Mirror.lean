module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rewind
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Truss
public import OAI.NumberTheory.Langlands.BUP.Inlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Radar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Scale

/-!
# Mirror interface: viewing positive eras in the sample

Used on either X or Y side. Mirror reads the era sample comparison
through a packed mint and scanner. On clip generators, live ticks
are calibrated all the way through to the literal plate assemblies.

The sparse calibration is important: through a lease on that
generator there will be a second object (target), initially *not*
known to correspond through the comparison; this will follow by
calculating its scan in terms of the generator's.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open _root_.CategoryTheory DG Supply PIT Emission Cuisine Stand Filter

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {π : (W.bind Z).Reindex U}
variable {F : Face} {m : S.Records}

variable (x π F m)

/-- The row coefficients in the tracer. -/
abbrev pigment := fun j : I => ((x.lamp m) j).H
abbrev Tracer := Heart.Truss W Z U (pigment x m) π.piece

-- Explicit params due to frequent use over varying x with same coefficients.
abbrev yr (i) := x.pull (π.piece i)
abbrev mr (i) := m.pull (π.piece i)
abbrev Ink := Scale W (fun i => coeff (yr x π i) (Z i) (mr π m i))

abbrev sea := (x.repeatBook π F m .direct).bup
abbrev dive := (bareDepot K .direct).scan x π F m

abbrev cgraph := (x.clips π F m).grove.seeds F.plainHead.eff
abbrev flap := (x.clips π F m).forget F.plainHead.eff
abbrev dap := (x.clips π F m).lift F.plainHead.eff
abbrev pel := ((gen x U F m).pre (flap x π F m)).post (dive x π F m).h

/-- Sparse era image of the Clip representation. -/
abbrev River :=
  (sea x π F m).Inlet (dap x π F m)
    (x.clipRows π F m .direct) (pel x π F m)

variable {x π F m} (q : Tracer x π m) (d : Ink x π m)

abbrev inked := d.flat q.E

-- Moors at annual objects.
variable (x U m) in
abbrev Salable (a : Batch (x.machine m).N) : Prop :=
  (plank U (x.lamp m)).ok (glow (x.lamp m) a)

abbrev moorYear (a : Batch (x.machine m).N) (k : Salable x U m a) :
    d.tank.Moor (fun _ => True)
      (fun i _ => (d.row i).up.obj (meal (Z i) ((yr x π i).lamp (mr π m i))
        (a.retake (π.piece i))))
      ((inked q d).up.obj (meal U (x.lamp m) a)) :=
  d.moor (q.clasp _ k)

theorem haulYear {a b} (k : Salable x U m a) (l : Salable x U m b)
    (f : Tape (x.machine m) a b) :
    ∃ t : (moorYear q d a k).Haul (moorYear q d b l)
        ((inked q d).up.map (mealMap U (x.lamp m) f)),
      ∀ i, t.sees i trivial trivial =
        (d.row i).up.map (mealMap (Z i) ((yr x π i).lamp (mr π m i)) (fun j => f (π.piece i j))) :=
  d.haul _ _ _ _ (q.rel _ _ k l (f.map (x.lamp m)))

variable (x π F m) in
abbrev rowBill (i) := bill (yr x π i) (Z i) F (mr π m i)

variable (π) in
def retag (p : (test x U F m).Packet) (i) :
    Sheet ((yr x π i).machine (mr π m i)).N Idle :=
  ⟨p.val.box.retake (π.piece i), p.val.tag.retake (π.piece i)⟩

variable (π) in
abbrev Lasts (p : (test x U F m).Packet) (i : L) : Prop :=
  (rowBill x π F m i).edict.program.ok (retag π p i)

abbrev retick (p : (test x U F m).Packet) (i) (h : Lasts π p i) :
    (rowBill x π F m i).test.Packet := ⟨_,h⟩

set_option backward.isDefEq.respectTransparency.types false in
variable (F) in
/-- One calibration of era sampling against contact fees, across an entire pencil. -/
structure Mirror where
  safe : (sea x π F m).Afloat
  stock : ∃ b, (x.repeatBook π F m .direct).Stock b
  shows {z} : z ∈ F.cone.tube →
    (dive x π F m).Shows ((venue x U F m).P.price z)
      ((x.repeatBook π F m .direct).book.P.price z) 1
  river : River x π F m
  radar : Radar (sea x π F m) (fun i => (d.row i).metal) (Pt := F → ℚ) atTop
  tick : (F → ℚ) → (test x U F m).Packet
  label t : (test x U F m).label (tick t) = t
  draw : Draw x U F m (inked q d)
  ken t : (dive x π F m).h ⋙ radar.read t ≅ see x U F m (inked q d) (tick t)

  ok : L → Prop
  large : ∀ᶠ i in W.f, ok i
  lasts t i : ok i → Lasts π (tick t) i
  wet i : ok i → Draw (yr x π i) (Z i) F (mr π m i) (d.row i)
  glance t i (h : ok i) :
    radar.wet t i ≅
      see (yr x π i) (Z i) F (mr π m i) (d.row i)
        (retick (tick t) i (lasts t i h))

  /-- Live ticks on clips are through annual assemblies. The calibration
  uses *one* drawing on each row: a haul from the scanner output to the
  reading of the plate meal which agrees with the frame iso (a.e.). -/
  focus (v : (cgraph x π F m).Obj) t
      (g : (bill x U F m).roll.live ((flap x π F m).obj v) (tick t)) :
    ∃ k, ∃ t' : ((radar.ferry t).sail (river.moor v)).Haul
        (moorYear q d ((bill x U F m).plate ((flap x π F m).obj v) (tick t).val).box k)
        ((ken t).hom.app _ ≫ (take draw _ _ g).hom),
      ∀ᶠ i in W.f, ∀ h a, ∃ l,
        t'.sees i a trivial =
          (glance t i h).hom.app _ ≫
            (take (wet i h) ((dap x π F m i).obj v a)
              (retick (tick t) i (lasts t i h)) l).hom

class MirrorLaw : Prop where
  exists_mirror
      {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {π : (W.bind Z).Reindex U} {F : Face} {m : S.Records}
      {p : x.Buttons} {s : ℕ → ℕ}
      (q : Tracer x π m) (d : Ink x π m)
      (choir : x.Choir π p s F m) :
    Nonempty (Mirror F q d)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
