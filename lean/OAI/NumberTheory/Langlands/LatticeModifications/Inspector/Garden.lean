module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Sage
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Sward
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Gala
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.High
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Glue

/-!
# Running Sage from warranty activation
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

variable {D : Daylight S} {r : Reservoir} {c : Census} {s : Foyer P I}
  {K : Set S.clock.Color} {j : ℕ}
  {g : Rise P.l Unit} {bare : Pantry g} {M : α → Pantry g}
  {v : α → S.FanMap} {o : α → Ribbon P.out S}

private lemma split [Fintype α] (u : s.Brace D r K j bare M v o) (p : s.Pin o)
    {z} (hz : 0 ≤ z) :
    ∀ᶠ x in Oriel.upper s.G, (stage s j).Split z o (fun k => (M k).rate D K) x := by
  have live : ∀ᶠ x in Oriel.upper s.G, ∀ k, ∃ q ∈ Set.Ioo 0 ((M k).rate D K),
      XP.Live s.G q x z := by
    refine eventually_all.mpr fun k => ?_
    obtain ⟨q,h⟩ := Set.nonempty_Ioo.mpr ((M k).rate_pos D K)
    exact (Oriel.upper_live u.act.ne h.1 hz).mono fun _ l => ⟨q,h,l⟩
  have bu : ∀ᶠ x in Oriel.upper s.G, ∀ k (a : Finset α), k ∉ a →
      OrdLE s.station x ⊤ (s.badge (o k) z ⊔ meet a (fun i => s.badge (o i) z)) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun a =>
      eventually_all.mpr fun n => p.bu hz n
  have twin := p.joint_badge hz Finset.univ
  filter_upwards [live,bu,twin.2,twin.1,p.joint_visible hz Finset.univ] with x l b L R vis
  exact ⟨l,b,L,R,vis⟩

variable [Serre.Available.{0}]

structure Garden (W : Palace S) (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  port : Port W D r c
  republic : Republic W D r
  flora (A : Donor W) (w : A.act.Warranty W.shop A.l (W.fleet A.p)) :
    Flora D (c.emblem A.l) w
  press (A : Donor W) (w : A.act.Warranty W.shop A.l (W.fleet A.p)) :
    Press w

variable (κ : Garden W D r c)

include κ

private lemma Garden.frond (A : Donor W) : Frond D r c A.out A.l :=
  let f := κ.flora A (κ.port A).warrant
  { fuel := (κ.port A).ignition.fuel
    balm := f.balm
    gala cam paid := gala cam paid f.balm f.abundant f.pours }

variable [SprintKit] [WagesLaw] [HaveLocale]

private lemma hall (u : s.Brace D r K j bare M v o) (e : (stage s j).Exposure) :
    Nonempty (Theatre.Booth e (c.emblem P.l)) := by
  obtain ⟨a, -⟩ := FieldSetup.FanMap.glue_coin P.l (fun j : Empty => j.elim) (fun i => i.elim)
  have fuel := (κ.frond P.toDonor).fuel
  obtain ⟨_,clear⟩ := u.gate.serve fuel a
  have spring := (κ.flora P.toDonor s.wa).vernal.approve fuel (play u) clear
  obtain ⟨show_⟩ := spring.showpiece
  exact ⟨(spring.agrees e show_).booth⟩

theorem Garden.sage : Sage W D r c where
  port := κ.port
  republic := κ.republic
  frond := κ.frond
  vernal A w := (κ.flora A w).vernal
  warm A w := (κ.flora A w).warm
  concert := by
    intro P _ _ _ s _ _ _ _ _ _ _ u
    let fuel := (κ.frond P.toDonor).fuel
    exact Theatre.concert (κ.flora P.toDonor s.wa) (κ.press P.toDonor s.wa)
      ((play u).held u.gate.toCove) u.gate.pins u.gate.slots
      (fun k => (u.clear k).toGate.campaign fuel (play u).toBerth _)
      (fun k => (u.clear k).paid (play u).toBerth)
      (hall κ u)
      (split u (κ.republic.quest u).toPin)

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
