module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Rates
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Resonance
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Stage
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Witness

/-! Retuned peer, transferring squeeze costs. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open Epic.Crate
variable (Q)

/-- Twin flyers, one bright (single address). -/
structure Kin (a b : Client M) (m : ℝ) : Prop where
  flies : Fly Q a m
  twin : Fly Q b m
  bright : Cell r b.A
  obs_eq : obs r b.A = obs r a.A
  same (u : s.Pair → ℝ) :
    SmallFee u →
    (∀ x, Squeeze r x x (Q.screen u) (Q.screen u)) →
    Echo (head Q a) (cut Q a u) (head Q b) (cut Q b u)

variable {Q}
variable [PrintingKit] (B : Bank Q paint)
include B

lemma Bank.twins {x a m c} (z : Speaking r x a m c) :
    ∃ b, Kin Q a b (c / Q.W) := by
  obtain ⟨b,y,t,h⟩ := z.fresh B.wind.retune
  obtain ⟨f,i,map⟩ := B.wind.swap.words z y (.inr h)
  refine ⟨b,B.fly z,B.fly y,t,(obs_congr h).symm, fun u hu g => ?_⟩
  apply echo_iso (B.famous z).flat (B.famous y).flat i
  change f.push ((window Q).dial.get ((window Q).ballad a u)) =
    (window Q).dial.get ((window Q).ballad b u)
  rw [(B.famous z).get hu,(B.famous y).get hu]
  exact map _ (g x)

lemma Bank.seat {A} (z : Noble r A) : ∃ E b, Kin Q ⟨A,E⟩ b 1 := by
  rcases z with ⟨x,m,q⟩ | ⟨buyer,t⟩
  · obtain ⟨E,h⟩ := rent M r m B.basic.imprint.pos.le
    have hz : Speaking r x (⟨A,E⟩ : Client M) m Q.W :=
      ⟨q,tendsto_const_nhds.congr (fun i => (h i).symm)⟩
    exact ⟨E,by simpa only [div_self B.basic.imprint.pos.ne'] using B.twins hz⟩
  · obtain ⟨E,h⟩ := B.flight buyer zero_le_one
    exact ⟨E,_,h,h,t,rfl,fun _ _ _ => ⟨rfl,fun _ => rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
