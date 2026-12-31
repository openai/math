module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.DialReturns
import OAI.NumberTheory.Langlands.LatticeModifications.Podium.Endpoint
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ReturnPitch

/-!
# Returning a dialled shine
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open scoped Ac
open Filter
open Supply
open scoped Topology
open PIT Emission

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}
  {c : Calendar x b y} {F : Face} {m : S.Records} {n : T.Records} {p : ℝ}
  {a : ℚ} {t : Narrow x} {u : Narrow y} {d : ℕ}

open Podium

theorem DialAccord.shining {κ : ℕ} (h : DialAccord κ c F m n p) (peel : Peeling) {fare}
    (bot : ∀ z, (t.duo F a m).cut z true = ⊥)
    (s : ∀ a, DialSurface κ t U F a m)
    (r : Twinkles c F t u m n) (c' : Plashes c F t u m n)
    (v : Shine κ u V F a n d fare) :
    Shine κ t U F a m d (fun w z => fare w z / p) := by
  have z z : Shore c F m n (brow t m z) (brow u n z) := r.shore a z false
  exact shine peel h.oldLamp bot v.pos v.unary h.old
    (fun p q => h.pledge (s _) r c' (v.pledge p q))
    (fun l => h.limit .top (z _) (fun _ _ => v.fee l) _ _)
    (fun w => (v.cont w).div_const p)
    (fun l m e => h.le (z _) (z _) (v.anti l m e))

end OAI.NumberTheory.Langlands.LatticeModifications.XP
