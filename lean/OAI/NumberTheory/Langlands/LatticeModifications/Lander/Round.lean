module

public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Exhibit
public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.LowGadget
public import OAI.NumberTheory.Langlands.Obs.OnArrow

/-!
# A round of postings

Criterion for providing a kiln Press. Work over a source spine `L`:
it maps to the bench by a functor bijective on objects, and maps also
to each target gear. On the source socket choose an exhibit, capturing
the sal cuts of the source depot.

* `picked`: specializes exhibited cuts on spine wires into an ambient
  port.
* `cast`: embeds target ultraproduct cuts into the same port.
* Sal cuts can be read on both sides; ink arrows specialize as graphs;
  paid arrows retain rank.
* Static wires (the common `K`) run through the spine.

We also assume a saturated loom (always furnished at actual gears).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Mirror Filter
open scoped Ac Topology

variable {L : Ac.{0}} [Tensor L] {I : Type}

/-- Represent gear cuts on the spine. -/
structure Broadcast (U : UFrame I) (A : I → Gear) (z : ∀ i, TFun L (A i).N)
    {T : Ac.{0}} [Abel T] [Measured T] {F : AF L T} (p : Porthole F) where
  cls {X} : (∀ i, (A i).c.Cut (z i X)) → Sb (F X)
  top (X) : cls (X := X) (fun _ => ⊤) = ⊤
  sup {X} (x y : ∀ i, (A i).c.Cut (z i X)) :
    cls (fun i => x i ⊔ y i) = cls x ⊔ cls y
  rank {X} (x : ∀ i, (A i).c.Cut (z i X)) :
    Tendsto (fun i => (A i).c.size (x i) / (A i).c.W)
      U.f (𝓝 ((len T).sb (cls x) / p.W))
  map {X Y} (f : Mor X Y) (x : ∀ i, (A i).c.Cut (z i X)) :
    cls (fun i => (A i).c.map ((z i).map f) (x i)) = (F.map f).push (cls x)
  cyl {X} (Y) (x : ∀ i, (A i).c.Cut (z i X)) :
    cls (fun i => ((A i).c.port.pull (z i)).cyl Y (x i)) = p.cyl Y (cls x)

def Saturated (U : UFrame I) (A : I → Gear) : Prop :=
  ∃ l : Loom U A, l.H.c.ev.Full ∧ l.H.c.ev.Faithful

variable {B : Bench} {s : Socket B}

structure Round (D : Depot s.palet) (θ : TFun L B.N)
    (U : UFrame I) (A : I → Gear) (z : ∀ i, TFun L (A i).N) where
  bij : Function.Bijective θ.obj
  script : D.Script θ
  e : s.Exhibit
  exhibits {X} {a : s.palet.Cut X} : D.sal a → e.sal a
  T : Ac.{0}
  [abel : Abel T]
  [measured : Measured T]
  F : AF L T
  p : Porthole F
  picked : (e.port.pull θ).Spec p
  cast : Broadcast U A z p
  sal {X} (a : s.palet.Cut (θ X)) : D.sal a → ∃ y, picked.sb (e.take a) = cast.cls y
  arrow {X Y} (f : Mor (θ X) (θ Y)) (h : D.ink.allows f) :
    ∃ g : Mor (F X) (F Y),
      picked.watch.Rel (e.ev.map f) g ∧
      (D.paid (D.ink.arrow h) → g.push ⊤ = picked.sb ((e.ev.map f).push ⊤))

attribute [instance] Round.abel Round.measured

variable {U : UFrame I} {A : I → Gear} {K : Ac.{0}} [Tensor K]

structure Bridge (D : Depot s.palet) (θ : TFun L B.N)
    (z : ∀ i, TFun L (A i).N)
    (F : TFun K B.N) (J : ∀ i, TFun K (A i).N) where
  wire : TFun K L
  src : (wire.seq θ).TIso F
  tgt (i) : (wire.seq (z i)).TIso (J i)
  ink (X) : D.ink.allows (src.app X).hom ∧ D.ink.allows (src.app X).inv

variable {D : Depot s.palet} {θ : TFun L B.N} {z : ∀ i, TFun L (A i).N}
  {F : TFun K B.N} {J : ∀ i, TFun K (A i).N}

def Round.Law (r : Round D θ U A z) (b : Bridge D θ z F J) : Prop :=
  ∃ m : Press D F U A J, ∀ X a x, D.sal a →
    (m.View X a x ↔
      r.picked.sb (r.e.take (s.palet.map (b.src.app X).inv a)) =
      r.cast.cls (X := b.wire X) fun i => (A i).c.map ((b.tgt i).app X).inv (x i))

class RoundKit : Prop where
  law {L : Ac.{0}} [Tensor L] {I : Type} {B : Bench} {s : Socket B}
    {U : UFrame I} {A : I → Gear} {K : Ac.{0}} [Tensor K]
    {D : Depot s.palet} {θ : TFun L B.N} {z : ∀ i, TFun L (A i).N}
    {F : TFun K B.N} {J : ∀ i, TFun K (A i).N}
    (r : Round D θ U A z) (b : Bridge D θ z F J) :
    Saturated U A → r.Law b

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
