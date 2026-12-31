module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Boost.Run.Chamber

/-!
# Offering tickets at all requested turns
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

open Peak Rees LongBridge
variable [Serre.Available.{0}]

namespace Boost.Run
variable (k : Run r) {i : ℕ} {z : Worth.Mask S} {a : Bool} {x : Qty} {u : ℚ}

omit [Serre.Available] in
private lemma wider {F : Face} {a A} (le : a < A) (l : XP.Live F a x u) : XP.Live F A x u :=
  ⟨l.white,l.nonneg,l.le.trans (mul_le_mul_of_nonneg_right le.le
    (Finset.sum_nonneg fun _ _ => l.white.nonneg _))⟩

lemma foot (a : Bool) : ∀ᶠ i in k.J.f,
    Underwritten (r := r) (a := a) ((k.m.spindle i).rig a) := by
  obtain ⟨z,t⟩ := k.live
  filter_upwards [k.staged _ t] with i o
  obtain ⟨_,_,v⟩ := o
  exact k.depot.basics.foot v.head _ _

abbrev Stay (i : ℕ) (a : Bool) (x : Qty) (u : ℚ) :=
  Recess (k.b.side a).d (k.m.D r i a) x (k.m.axis i a u)

variable [ShadeTools] [Keel.PivotLaw]
lemma offers (turn : (k.b.side a).turn x u) :
    ∃ t, (k.b.side a).Offers k.J x u t ∧ ∀ᶠ i in k.J.f, k.Stay i a x u (t i) := by
  obtain ⟨A,wide,e,h⟩ : ∃ A wide e, (k.b.side a).lights →
      k.m.Lit k.J k.b k.wash.S a A wide e := by
    by_cases l : (k.b.side a).lights
    · obtain ⟨_,_,_,g⟩ := k.warm.lit _ l
      exact ⟨_,_,_,fun _ => g⟩
    exact ⟨0,fun _ _ => ⊥,0,fun d => (l d).elim⟩
  have aim : ∀ᶠ i in k.J.f, (k.b.side a).lights →
      XP.AimsAt (P.side a) A (k.m.axis i a) (k.m.Q i a).ledger.heading := by
    by_cases l : (k.b.side a).lights
    · exact (h l).aim.mono fun _ v _ => v
    exact .of_forall fun _ d => (l d).elim
  let q i t := Budget (k.b.side a) A (k.m.plates r a i) x u t ∧ k.Stay i a x u t
  have some : ∀ᶠ i in k.J.f, ∃ t, q i t := by
    filter_upwards [k.warm.yaw turn,aim,k.foot a] with i y mv g
    exact from_coffer (p := k.b.side a) (D := k.m.D r i a) (A := A)
      (w := x) (b := u) (L := k.m.axis i a)
      g.posted (g.low.trans (k.warm.dim a)) g.licensed g.rates g.cashes y mv
      (fun l => wider (h l).wind.laminate.wide ((h l).in_view turn))
  let : Nonempty (Baton M) := ⟨fun _ _ _ => True⟩
  let t i := Classical.epsilon (q i)
  have tq : ∀ᶠ i in k.J.f, q i (t i) := some.mono fun _ => Classical.epsilon_spec
  exact ⟨t,wind_offer (fun l => (h l).wind) (fun l => (h l).in_view turn)
    (tq.mono fun _ => And.left),tq.mono fun _ => And.right⟩

omit [ShadeTools] [Keel.PivotLaw] in
lemma tickets (turn : (k.b.side a).turn x u) {t : ℕ → Baton M}
    (q : ∀ᶠ i in k.J.f, k.Stay i a x u (t i)) :
    ∀ z,
      ∀ᶠ i in k.J.f, k.choir.Every i z (fun D _ => Choir.Ticket D a x u (t i)) := by
  refine fun z => q.mono fun i stay => k.every fun o g => ⟨?_,?_⟩
  · cases a <;> exact k.warm.supports turn
  · intro n Y G f d paid
    have vouched := stay.has d paid
    have cap := (k.depot.edition g.2).capsule
    intro h pos
    cases a
    · exact cap.left vouched pos
    · exact cap.right vouched pos
