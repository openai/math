module
public import OAI.NumberTheory.Langlands.LengthRanked

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Steam
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Press

/-!
# The thermostat interface: from steam to vacuum

* Stove: one actor (with cost, depot) and one family of actual windows,
  over one system of base wires in common. Ordinary page quotients at
  the actor and at the windows. Putative views of actor kernels.
* Stove.Burns: all conditions on a single stove besides pressure.
  Includes a press comparing costs. The binary dust on the actor must
  have been obtained in such a way as to have a **firm** price
  comparison despite the possible drop of image rank.
* Baked: now on a family of stoves, the pressure conditions.
  The putative views must be close to actual kernels. On the actual
  windows we have the packed obstruction, simplex-translation and
  cube estimates encapsulated in Steam.
* Thermostat: given uniformity settings for Steam we can find
  uniform vacuum settings so that whenever Baked, the actors
  satisfy the Oracle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open Supply Vacuum Dust
open Filter Topology
open scoped Ac

/-- One stove. -/
structure Stove where
  K : Ac.{0}
  [tensorK : Tensor K]
  N : Ac.{0}
  [tensor : Tensor N]
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  G : Palet N C
  D : Mirror.Depot G
  F : TFun K N
  ι : Type
  V : UFrame ι
  A : ι → Mirror.Gear
  J : ∀ k, TFun K (A k).N
  m : Mill K Badge
  g : Chart m F
  h : ∀ k, Chart m (J k)
  view : (X : Badges) → ∀ k, (A k).c.Cut (J k (m.b.v X))

attribute [instance] Stove.tensorK Stove.tensor Stove.abel Stove.measured

namespace Stove
variable (s : Stove)

abbrev Press := Mirror.Press s.D s.F s.V s.A s.J

def ker (X : Badges) := s.G.comap (s.g.π X) ⊥

def actual (k : s.ι) (X : Badges) :=
  (s.A k).c.comap ((s.h k).π X) ⊥

def error (X : Badges) (k : s.ι) :=
  dist (s.view X k) (s.actual k X) / (s.A k).c.W

def Sees (S : Shelf) (M : s.Press) : Prop :=
  ∀ {X}, Used S X → M.View _ (s.ker X) (s.view X)

structure Burns (S : Shelf) : Prop where
  market : s.G.Market
  depot : s.D.Ready
  onGear (k) : (s.A k).On
  valid : s.m.Valid S.inventory
  heated : s.m.Heated S.inventory
  quotient : s.g.Quotient S.inventory
  light : s.g.mill.Light s.G.rank S.inventory
  signed : s.g.weave.Valid S.inventory
  firm : s.g.weave.Firm S.inventory s.G.counter
  quotient_actual : ∀ᶠ k in s.V.f, (s.h k).Quotient S.inventory
  light_actual (k) : (s.h k).mill.Light (s.A k).c.rank S.inventory
  press : ∃ M : s.Press, s.Sees S M

end Stove

variable {I : Type}

abbrev era (U : UFrame I) (s : I → Stove) :=
  U.bind (fun i => (s i).V)

structure Baked (U : UFrame I) (S : Shelf) (d : Dial) (r : I → RateCard)
    (s : I → Stove) (v : Volume) : Prop where
  burns : ∀ᶠ i in U.f, (s i).Burns S
  small {X} : Used S X →
    AtMost (era U s) (fun w => (s w.1).error X w.2 / (r w.1).unit X) 0
  steam : Steam (era U s) S d (fun w => r w.1)
    (fun w => (s w.1).A w.2) (fun w => ((s w.1).h w.2).mill) v

def Good (d : Dial) (T : Tune) : Prop :=
  ∀ {I : Type} {U : UFrame I} {S r s v}, Baked U S d r s v →
    Oracle U S T r (fun i => (s i).G.counter) (fun i => (s i).g.weave) v

class Thermostat : Prop where
  good (d : Dial) : ∃ T, Good d T

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
