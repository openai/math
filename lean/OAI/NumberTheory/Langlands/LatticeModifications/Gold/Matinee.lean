module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Finery

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-! # Actual booth conclusions of the premiere and exchange criteria -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Topology.Langlands

section

open PIT LongBridge
open scoped Ac
variable {I : Type} [Serre.Available.{0}] {B : Machine I} {p : Lamps B}
  {U : UFrame I} {d : WheelDial U p} {A : Type} [GeneralizedBooleanAlgebra A]
  {a : Batch B.N} {x y : Chest A d a} {Ω : A} {j : ℚ}

/-- Identity on all portfolios (applied to a fee-changing ticket). -/
def tear (B : Machine I) (a) : Tape B a a :=
  fun _ ↦ Mat.id _ _ _

lemma tear_id : wireMap U p (tear B a) = aid _ := by
  unfold wireMap
  refine Eq.trans ?_ ((wheel U p).fuse.map_aid _)
  congr 1
  funext i
  change (p i).eye.map (B.fire i (Mat.id _ _ _)) = aid _
  rw [B.fire_id,Bench.Eye.map_aid]

abbrev route (x y : Chest A d a) (Ω : A) (j : ℚ) (c : A) :=
  y.map x (tear B a) ≫ₐ x.beta Ω j c

def Gleaming (x y : Chest A d a) (Ω : A) (j : ℚ) : Prop :=
  ∀ ⦃Z⦄ (q : Mor (x.delta Ω j) Z),
    x.beta Ω j Ω ≫ₐ q = 0 →
    (∀ c, y.map x (tear B a) ≫ₐ x.beta Ω j c ≫ₐ q = 0) →
    q = 0

def Reaches (x y z : Chest A d a) (Ω : A) (j : ℚ) (c : A) : Prop :=
  ∀ G, (∀ c' ≤ c, (route x y Ω j c').range ≤ G) → (route x z Ω j c).range ≤ G

end

open PIT Supply Custodian Clerk Ministry
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
  {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
  [Serre.Available.{0}]
  {Q : Floor r h e}
  {paint : Worth.Paint S r} {x : Qty} {b : Batch M.N} {j : ℚ}
open LongBridge
open scoped Ac

variable [r.U.CI] (t : Theater Q paint x b j)
include t

theorem reaches {d f g Z} (fund : Fund Q paint d f x j) (hg : e.P.O.Valid g)
    (cue : Funds t.D (e.toll d f) (e.toll (!d) g) j Z) :
    Reaches (par Q x b) (row Q x b d f) (row Q x b (!d) g) Ω j Z :=
  fun _ ↦ t.exchange tear_id fund hg cue

variable [(l.roster Unit).Valid] [T2Space (Label S)] [BorelSpace (Label S)]

theorem gleaming (ok : letI := l.action; l.geometry.OK) (k : IsCO (box l))
    {f} (p : Premiere Q paint x j f) :
    Gleaming (par Q x b) (row Q x b false f) Ω j := by
  intro Z q diag paid
  have e : q.ker = ⊤ := t.generate tear_id ok k p
    (Mor.range_le_ker_iff.mpr diag) (fun c _ ↦ Mor.range_le_ker_iff.mpr (by
      rw [Mor.seq_assoc]; exact paid c))
  have : (aid _).range ≤ q.ker := by rw [e]; exact le_top
  simpa using Mor.range_le_ker_iff.mp this

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
