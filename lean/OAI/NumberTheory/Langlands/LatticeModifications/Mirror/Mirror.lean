module

public import OAI.NumberTheory.Langlands.LatticeModifications.CubeDepot
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Gadget
public import OAI.NumberTheory.Langlands.TFun.TIso
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub
public import OAI.NumberTheory.Langlands.PiCat
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Specialization of a depot, observations and stepped windows

These interfaces isolate the passage between actors and ordinary
integral-section windows. A *mirror* has

* an actor with a depot and a functor from a base of ambient wires;
* actual windows varying in an ultrafilter frame;
* a stepped window, specialized from the actor.

A cut of a base wire at the actor (if salable) specializes to a cut at the
stepped window; there it can be viewed as a family of cuts at the actual
windows. Spectrum and pressure estimates will apply to these views.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mirror

open CategoryTheory.Langlands
open scoped Ac
open Filter Topology

section

variable {N C : Ac} [Tensor N] [Abel C] [Measured C] {G : Palet N C}
variable {N' C' : Ac} [Tensor N'] [Abel C'] [Measured C']

/-- Specialization on salable cuts (unspecified on the rest).
Incidences specialize, but ranks can drop. -/
structure Dye (L : Shop G) (H : Palet N' C') where
  f : TFun N N'
  rank (X : N) : H.rank (f X) = G.rank X
  sp {X : N} : G.Cut X → H.Cut (f X)
  size {X : N} {A : G.Cut X} : L.sal A →
    H.size (sp A) / H.W = G.size A / G.W
  leads {X Y : N} {A : G.Cut X} {B : G.Cut Y} {a : Mor X Y} :
    L.sal A → L.sal B → G.Leads A a B → H.Leads (sp A) (f.map a) (sp B)
  wr {X : N} {A : G.Cut X} : L.sal A → ∀ Y,
    sp (G.wr A Y) = H.map (f.mul X Y).hom (H.wr (sp A) (f Y))
  paid {X Y : N} {a : Mor X Y} : L.paid a →
    H.map (f.map a) ⊤ = sp (G.map a ⊤)

end

/-- Bundled gadget. -/
structure Gear where
  N : Ac.{0}
  C : Ac.{0}
  [tensor : Tensor N]
  [abel : Abel C]
  [measured : Measured C]
  [tauDepth : TauDepth C]
  [semTensor : SemTensor C]
  [profileTensor : ProfileTensor C]
  g : Gadget N C

attribute [instance] Gear.tensor Gear.abel Gear.measured Gear.tauDepth Gear.semTensor
  Gear.profileTensor

abbrev Gear.c (H : Gear) := H.g.c

/-- The availability properties used at actual windows of a mirror. -/
structure Gear.On (H : Gear) : Prop extends H.g.Ready where
  floats {F : H.N} : H.c.rank F = 1 → H.c.Floats F

variable {I : Type}

/-- The stepped gear, receiving wires and cuts. -/
structure Loom (U : UFrame I) (A : I → Gear) where
  P : FullSub (Ac.pi (fun i => (A i).N))
  [mulClosed : P.MulClosed]
  [unitClosed : P.UnitClosed]
  mem (X : Ac.pi (fun i => (A i).N)) :
    (∃ b, ∀ᶠ i in U.f, (A i).c.rank (X i) ≤ b) → P.mem X
  H : Gear
  e : TFun P.cat H.N
  knit (X : P.cat) : ((i : I) → (A i).c.Cut (X.val i)) → H.c.Cut (e X)
  rank (X : P.cat) :
    Tendsto (fun i => (A i).c.rank (X.val i)) U.f (𝓝 (H.c.rank (e X)))
  size (X : P.cat) (s : ∀ i, (A i).c.Cut (X.val i)) :
    Tendsto (fun i => (A i).c.size (s i) / (A i).c.W) U.f
      (𝓝 (H.c.size (knit X s) / H.c.W))
  map {X Y : P.cat} (a : Mor X Y) (s : ∀ i, (A i).c.Cut (X.val i)) :
    H.c.map (e.map a) (knit X s) = knit Y fun i =>
      (A i).c.map ((P.incl.map a).coord i) (s i)
  sup (X : P.cat) (s t : ∀ i, (A i).c.Cut (X.val i)) :
    knit X (fun i => s i ⊔ t i) = knit X s ⊔ knit X t
  wr (X : P.cat) (s : ∀ i, (A i).c.Cut (X.val i)) (Y : P.cat) :
    knit (X ⊗ₒ Y) (fun i => (A i).c.wr (s i) (Y.val i)) =
      H.c.map (e.mul X Y).hom (H.c.wr (knit X s) (e Y))
  onto (X : P.cat) : Function.Surjective (knit X)
  tail {X Y : P.cat} : (∀ᶠ i in U.f, Nonempty (IsoA (X.val i) (Y.val i))) →
    Nonempty (IsoA (e X) (e Y))

attribute [instance] Loom.mulClosed Loom.unitClosed

variable {U : UFrame I} {A : I → Gear}
variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {G : Palet N C} {L : Shop G}
variable {K : Ac.{0}} [Tensor K]

/-- A post: comparison of a depot with a step of actual windows via specialization.
Only a base of ambient wires is given at all the actual windows.
The `battery` condition means any actor-wire has some realization there
(no functoriality required).
-/
structure Post (L : Shop G) (F : TFun K N) (U : UFrame I) (A : I → Gear)
    (J : (i : I) → TFun K (A i).N) where
  loom : Loom U A
  d : Dye L loom.H.c
  bounded (X : K) : loom.P.mem (TFun.pi J X)
  agree : (F.seq d.f).TIso ((loom.P.liftT (TFun.pi J) bounded).seq loom.e)
  battery (E : N) : ∃ X, Nonempty (IsoA (d.f E) (loom.e X))

namespace Post

variable {F : TFun K N} {J : (i : I) → TFun K (A i).N}
variable (P : Post L F U A J)

abbrev b : TFun K P.loom.P.cat := P.loom.P.liftT (TFun.pi J) P.bounded

/-- Views in actual windows of an actor cut. -/
def View (X : K) (s : G.Cut (F X)) (t : (i : I) → (A i).c.Cut (J i X)) : Prop :=
  P.loom.knit (P.b X) t = P.loom.H.c.map (P.agree.app X).hom (P.d.sp s)

theorem views (X : K) (s : G.Cut (F X)) : ∃ t, P.View X s t :=
  P.loom.onto (P.b X) _

end Post
end OAI.NumberTheory.Langlands.LatticeModifications.Mirror
