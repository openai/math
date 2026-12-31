module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Blow
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sew
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Bend

/-!
# Doses

Pulse criteria for crossings. These are entirely raw, in the slots
themselves and a pair of dynamic tick systems. Peg denominators are allowed
both on the graph side and horizontally in the X tester.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG Emission Supply PIT Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {F : Face} {m : S.Records}
variable {I' : Type} {S' : Theme I'} {x' : Years K S'} {U' : UFrame I'}
  {F' : Face} {m' : S'.Records}
variable {G : Face} {h : Perch x U F G m} {G' : Face} {h' : Perch x' U' F' G' m'}
variable {M : Type}

abbrev Perch.Core (X : h.X ⟶ h'.X) :=
  Cache.Core h.hedgeX.grove h.posGen h'.posGen X.h

/-- For the reverse safety implication. -/
structure Perch.Core.Back {X : h.X ⟶ h'.X} (k : Perch.Core X) : Prop where
  fixture : Fixture h'.hedgeX.grove h'.posGen
    (⟨k.bend.obj,k.bend.num⟩ : k.J.Map h'.net)
  plain {v w} (e : k.J.edge v w) : (k.bend.peg e).shoot = Shoot.id _ _

namespace Perch

variable (h)

/-- Like `drive`, just in the tester (identity shot on the grain). -/
abbrev pedal (v : h.seed) {p p' : h.tX.Packet}
    (f : MX (x.machine m) p.val.box p'.val.box) :=
  let s := h.billX.stamp.batch
  ((((Shoot.id (x.machine m) v.grain).mx.wl s).wr p.val.box).seq
    (f.wl (s.mul v.grain.box))).tape (x.viewer m).mask

end Perch


namespace Perch

abbrev node (h : Perch x U F G m) (v : h.net.Obj) : h.seed := ⟨v.val,v.property⟩

structure Step (h : Perch x U F G m) (p p' : h.tX.Packet) where
  f : MX (x.machine m) p.val.box p'.val.box
  go : h.program.Go false p.val p'.val f

abbrev Step.arrow {p p'} (f : h.Step p p') : p ⟶ p' :=
  h.program.arrow p p' f.f

end Perch

namespace Trolley

variable (t : Trolley h M) (t' : Trolley h' M)

/-- Shoot over a tester arrow only. -/
abbrev heel (v : h.net.Obj) {p p' : h.tX.Packet} (f : h.Step p p') :=
  toll (h.pedal (p := p) (p' := p') (h.node v) f.f) t.sat

/-- Shoot over a grain arrow only, at a tester point. -/
abbrev spur (p : h.tX.Packet) {v w : h.net.Obj} (e : h.net.edge v w) :=
  toll (h.drive (v := h.node v) (w := h.node w) e p p (MX.id _ _)) t.sat

variable {T : Type} {l : Filter T} {H : Heart} {X : h.X ⟶ h'.X}

structure DoseS
    {a : Flute h.ey U G m l H} {b : Flute h'.ey U' G' m' l H}
    (g : Tube.Gate a.tube b.tube) (k : Perch.Core X)
    {d : Unit → ℕ} {σ} (p : h.tX.Pencil d σ) {σ'} (p' : h'.tX.Pencil d σ') where
  ok : k.J.Obj → Probe.Line ℚ d → Prop
  high v : ∀ᶠ i in Drape.lineHigh d, ok v i
  hot v i : ok v i → t.HotX (h.node (k.map.obj v)) (p.f.obj i)
  hot' v i : ok v i → t'.HotX (h'.node (k.bend.obj v)) (p'.f.obj i)
  pulse v i : ok v i → Tube.Pulse g
    (t.pierY a (h.node (k.map.obj v)) (p.f.obj i))
    (t'.pierY b (h'.node (k.bend.obj v)) (p'.f.obj i))
  wire {v w} (e : k.J.edge v w) :
    ∀ᶠ i in Drape.lineHigh d, ∀ u z,
      (pulse v i u).Move (pulse w i z)
        (t.spur (p.f.obj i) (k.map.map e))
        (t'.spur (p'.f.obj i) (k.bend.peg e))
        (t'.spur (p'.f.obj i) (k.bend.num e))
  horiz v {i j} (f : i ⟶ j) (u z) :
    ∃ (f₁ : h.Step (p.f.obj i) (p.f.obj j))
      (peg : h'.Step (p'.f.obj i) (p'.f.obj i))
      (f₂ : h'.Step (p'.f.obj i) (p'.f.obj j)),
      f₁.arrow = p.f.map f ∧
      peg.arrow ≫ p'.f.map f = f₂.arrow ∧
      (pulse v i u).Move (pulse v j z)
        (t.heel (k.map.obj v) f₁)
        (t'.heel (k.bend.obj v) peg)
        (t'.heel (k.bend.obj v) f₂)


structure DoseT
    {a : Flute h.ex U F m l H} {b : Flute h'.ex U' F' m' l H}
    (g : Tube.Gate a.tube b.tube) (k : Perch.Core X)
    (q : h.tY.Packet) (q' : h'.tY.Packet) where
  pulse v : Tube.Pulse g
    (t.pierX a (h.node (k.map.obj v)) q)
    (t'.pierX b (h'.node (k.bend.obj v)) q')
  wire {v w} (e : k.J.edge v w) :
    (pulse v).Move (pulse w)
      (haul (t.wy q) (k.map.map e).shoot)
      (haul (t'.wy q') (k.bend.peg e).shoot)
      (haul (t'.wy q') (k.bend.num e).shoot)

end Trolley

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
