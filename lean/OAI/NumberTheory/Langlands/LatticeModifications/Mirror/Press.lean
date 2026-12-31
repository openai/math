module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeBoard
public import OAI.NumberTheory.Langlands.Spigot.SpigotMap

/-!
# The press

Actor-facing interface to mirrors and probe issuance.

Given an actor with a depot and an ambient wire system:
* Use `Depot.Script` to check the latter is in ink.
* The depot can issue receipts (in ink) for probes through any salable cuts, even
  on arbitrary batteries.
* `Press` has a post. Use `View` for cuts at a base wire.
* Use a `Plate` to follow a parameter cut (realize the battery of a probe with
  precise rank one at all actual windows).

`Quote`: on any such plate, and for any multi-slot test with ambient entries and
salable boundaries, the price with actual probes is bounded in limit by the
price paid at the actor using receipts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mirror
open scoped Ac
open Filter Topology

variable {K N C : Ac.{0}} [Tensor K] [Tensor N] [Abel C] [Measured C]
variable {G : Palet N C} {I : Type}

namespace Depot

variable (D : Depot G)

/-- Check that the wire system is in ink. -/
structure Script (F : TFun K N) : Prop where
  arrow {X Y : K} (a : Mor X Y) : D.ink.allows (F.map a)
  mul (X Y : K) : D.ink.allows (F.mul X Y).hom ∧ D.ink.allows (F.mul X Y).inv
  unit : D.ink.allows F.unit.hom ∧ D.ink.allows F.unit.inv

variable {D} {F : TFun K N}

/-- Restriction to ink. -/
@[instance_reducible]
def Script.write (s : D.Script F) : TFun K D.cat where
  toAF := D.ink.lift F.toAF (@s.arrow)
  mul X Y := D.ink.iso _ (s.mul X Y)
  unit := D.ink.iso _ s.unit
  mul_nat f g := D.ink.faithful (F.mul_nat f g)
  assoc X Y Z := D.ink.faithful (F.assoc X Y Z)
  braid X Y := D.ink.faithful (F.braid X Y)
  lunit X := D.ink.faithful (F.lunit X)
  runit X := D.ink.faithful (F.runit X)

variable (D)

def inkSpigot {Y : N} (x : Spigot Y) (h : D.ink.allows x.val) :
    Spigot (D.ink.of Y) :=
  ⟨D.ink.of x.carrier, D.ink.arrow h⟩

/-- Receipt on the actor. -/
structure Receipt {Y : N} (E : N) (S : G.Cut (Y ⊗ₒ E)) (x : Spigot Y) : Prop where
  allows : D.ink.allows x.val
  ink : D.shop.Receipt (D.ink.of E) S (D.inkSpigot x allows)

end Depot

/-- At an actor: base wires in ink and a post. -/
structure Press (D : Depot G) (F : TFun K N) (U : UFrame I) (A : I → Gear)
    (J : (i : I) → TFun K (A i).N) where
  script : D.Script F
  p : Post D.shop script.write U A J

variable {D : Depot G} {F : TFun K N} {U : UFrame I} {A : I → Gear}
variable {J : (i : I) → TFun K (A i).N}

namespace Press

variable (M : Press D F U A J)

/-- A view of (typically) a salable actor cut. -/
def View (X : K) (s : G.Cut (F X)) (t : (i : I) → (A i).c.Cut (J i X)) : Prop :=
  M.p.View X s t

theorem views (X : K) (s : G.Cut (F X)) : ∃ t, M.View X s t :=
  M.p.views ..

/-- Realization at every actual window of an actor battery, allowing a spectator. -/
structure Plate (E : N) (V : (i : I) → (A i).N) where
  mem : M.p.loom.P.mem (Ac.piObj V)
  sp : M.p.loom.H.N
  rank : M.p.loom.H.c.rank sp = 1
  iso : IsoA (M.p.d.f (D.ink.of E) ⊗ₒ sp)
    (M.p.loom.e ⟨Ac.piObj V, mem⟩)

namespace Plate

variable {M} {E : N} {V : (i : I) → (A i).N} (T : M.Plate E V)

abbrev w : M.p.loom.P.cat := ⟨Ac.piObj V, T.mem⟩

def link (X : K) :
    IsoA (M.p.d.f (M.script.write X ⊗ₒ D.ink.of E) ⊗ₒ T.sp)
      (M.p.loom.e (M.p.b X ⊗ₒ T.w)) :=
  (((M.p.d.f.mul ..).symm.tensor (.refl _)).trans (tAssoc ..)).trans
    (((M.p.agree.app X).tensor T.iso).trans (M.p.loom.e.mul ..))

/-- Viewing a cut on a battery. -/
def View (X : K) (s : G.Cut (F X ⊗ₒ E))
    (t : (i : I) → (A i).c.Cut (J i X ⊗ₒ V i)) : Prop :=
  M.p.loom.knit (M.p.b X ⊗ₒ T.w) t =
    M.p.loom.H.c.map (T.link X).hom (M.p.loom.H.c.wr (M.p.d.sp s) T.sp)

theorem views (X : K) (s : G.Cut (F X ⊗ₒ E)) : ∃ t, T.View X s t :=
  M.p.loom.onto (M.p.b X ⊗ₒ T.w) _

end Plate

end Press

/-- The main price comparison. -/
def Press.Quote (M : Press D F U A J) : Prop :=
  ∀ {α ι κ : Type} [Finite α] [Finite ι] [Finite κ]
    {Y : α → K} {X : ι → K} {Z : κ → K}
    {E : α → N} {S : ∀ a, G.Cut (F (Y a) ⊗ₒ E a)}
    {x : ∀ a, Spigot (F (Y a))}
    {V : ∀ _a : α, (i : I) → (A i).N}
    {S' : ∀ a i, (A i).c.Cut (J i (Y a) ⊗ₒ V a i)}
    {x' : ∀ i a, Spigot (J i (Y a))},
    (∀ a, D.Receipt (E a) (S a) (x a)) →
    (∀ a, ∃ T : M.Plate (E a) (V a), T.View (Y a) (S a) (S' a)) →
    (∀ i a, (A i).c.Dives (V a i) (S' a i) (x' i a)) →
    ∀ {s : ∀ j, G.Cut (F (X j))} {t : ∀ k, G.Cut (F (Z k))}
      {s' : ∀ i j, (A i).c.Cut (J i (X j))}
      {t' : ∀ i k, (A i).c.Cut (J i (Z k))},
    (∀ j, D.sal (s j)) → (∀ k, D.sal (t k)) →
    (∀ j, M.View (X j) (s j) (fun i => s' i j)) →
    (∀ k, M.View (Z k) (t k) (fun i => t' i k)) →
    ∀ b : Board Y X Z, b.Valid →
      ∃ r ≤ (b.map F).pay G s t x / G.W,
        Tendsto (fun i =>
          (b.map (J i)).pay (A i).c (s' i) (t' i) (x' i) / (A i).c.W) U.f (𝓝 r)

/-- Interface for the price comparison theorem. -/
class MirrorKit extends BoardKit where
  quote {K N C : Ac.{0}} [Tensor K] [Tensor N] [Abel C] [Measured C]
    {G : Palet N C} {D : Depot G} {F : TFun K N}
    {I : Type} {U : UFrame I} {A : I → Gear} {J : (i : I) → TFun K (A i).N}
    (hD : D.Ready) (hA : ∀ i, (A i).On)
    (M : Press D F U A J) : M.Quote

end OAI.NumberTheory.Langlands.LatticeModifications.Mirror
