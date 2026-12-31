module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Frond
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Theatre.Concert
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.API

/-!
# Sage, day authorization at the actual assay
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open ArithmeticIntersections Arith
open KH Supply PIT Emission Filter LatticeModifications.Place Arith.Place
open Emolument Filigree Moray Wall Solo _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I α : Type}

abbrev stage (s : Foyer P I) (j : ℕ) : Theatre s.wa s.U P.y :=
  ⟨P.t,P.face,s.G,j,s.deck,s.m,s.H⟩

variable [Serre.Available.{0}]

structure Sage (W : Palace S) (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  port : Port W D r c
  republic : Republic W D r
  frond (A : Donor W) : Frond D r c A.out A.l
  vernal (A : Donor W) (w : A.act.Warranty W.shop A.l (W.fleet A.p)) :
    Vernal D (c.emblem A.l) w
  warm (A : Donor W) (w : A.act.Warranty W.shop A.l (W.fleet A.p)) :
    w.plate.Warm (W.bg.fuel S)

  concert {P : Pulp W} {I α : Type} [Fintype α] {s : Foyer P I}
      {K j} {g : Rise P.l Unit} {bare : Pantry g} {M : α → Pantry g} {v o} :
    s.Brace D r K j bare M v o →
    (stage s j).Concert (c.emblem P.l)
      (fun k => (M k).district D (v k))
      (fun k => (M k).rate D K) o

variable {D : Daylight S} {r : Reservoir} {c : Census} {s : Foyer P I}
  {K : Set S.clock.Color} {j : ℕ}
  {g : Rise P.l Unit} {bare : Pantry g} {M : α → Pantry g}
  {v : α → S.FanMap} {o : α → Ribbon P.out S}

omit [Serre.Available] in
lemma play (u : s.Brace D r K j bare M v o) : (stage s j).Play :=
  u.act.watch s.wa u.viable.toFits

lemma Sage.balm (h : Sage W D r c) (A : Donor W) : Balm A.out A.l D :=
  (h.frond A).balm

lemma Sage.campaign (h : Sage W D r c) (u : s.Brace D r K j bare M v o) (k : α) :
    Campaign ((M k).district D (v k)) D (c.emblem P.l)
      s.deck (stage s j).venue P.face s.G j K :=
  (u.clear k).toGate.campaign (h.frond P.toDonor).fuel (play u).toBerth _

open _root_.CategoryTheory
variable [Fintype α]

/-- Positivity criterion on depth vanishing through wages.
(Doesn't refer to cleared ribbons.) -/
def Refrain (c : Census) (s : Foyer P I) (j : ℕ) (a : α → District g)
    (mode : Seal.Mode) (w : s.seed) (z : ℚ) {d} (p : 0 < d) (le : d ≤ s.H)
    {X} (f : X ⟶ s.ord mode w) : Prop :=
  ∃ k, (stage s j).Reads (c.emblem P.l) a z k ∧
    Stern.Pos s.U s.G s.m mode w (expand s.wa s.m p le k) f

namespace Sage

variable (h : Sage W D r c) (u : s.Brace D r K j bare M v o)
    {mode : Seal.Mode} {w : s.seed} {z : ℚ} (hz : 0 ≤ z)
    {d : ℝ} (p : 0 < d) (le : d ≤ s.H)
    {X} {f : X ⟶ s.ord mode w}
include h u hz

lemma tests {k} (read : (stage s j).Reads (c.emblem P.l)
      (fun i => (M i).district D (v i)) z k) :
    s.Rune (Finset.univ.sup o) mode w z d f ↔
      Stern.Pos s.U s.G s.m mode w (expand s.wa s.m p le k) f :=
  let twin := (h.concert u).twin hz p le read
  let a := (h.republic.quest u).active mode w
  ⟨fun r => a.twin r twin.symm, fun r => a.twin r twin⟩

theorem criterion :
    s.Rune (Finset.univ.sup o) mode w z d f ↔
      Refrain c s j (fun i => (M i).district D (v i)) mode w z p le f :=
  let read := (h.concert u).reads hz p le
  ⟨fun r => ⟨_,read,(h.tests u hz p le read).mp r⟩,
    fun ⟨_,r,v⟩ => (h.tests u hz p le r).mpr v⟩

end Sage

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
