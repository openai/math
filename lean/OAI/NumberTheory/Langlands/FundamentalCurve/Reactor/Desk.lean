module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Market
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Compact

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


structure Desk (σ : Bool) (Y : Book) (S : Set (State Test₂)) (e : Form Test₂)
    (p ε : ℝ) where
  X : Book
  τ : Pay
  n : ℝ
  s : State Test₂
  trade : Trade σ p X Y τ n
  valid {U} : U ∈ ST.K → Valid X U
  centered : ∀ U, X.mean U = 0
  mass : X.mass = Y.mass
  bridge {t} : 0 ≤ t →
    X.down (A σ) t ≤ X.down (B σ) (t/2) + ST.δ * X.bill (x σ+dummy) t
  mem : s ∈ S
  legal : Legal ST.K s
  fixed : s.e = e
  room {U} : U ∈ ST.K → ∀ q : ℝ, 0 ≤ q → tranche (X.bill U) q ≤ s.w U
  tail : s.w (A σ) ≤ tranche (X.bill (A σ)) p + ε

namespace Desk

variable {σ : Bool} {Y : Book} (m : Market σ Y)
    {S : Set (State Test₂)} {e : Form Test₂} {p ε : ℝ}
    (d : Desk σ Y S e p ε)

def subsidy (σ : Bool) (Y : Book) :=
  (liquid (Y.call (A σ))).toReal + 2 * (liquid (Y.down (B σ))).toReal

include m

lemma cap {p0 : ℝ} (hp0 : 0 ≤ p0) (hp : p0 ≤ p) :
    tranche (d.X.bill (A σ)) p0 ≤ subsidy σ Y +
      ST.δ * (d.s.w (x σ+dummy) + d.s.w (y σ)) := by
  have a := (m.valid (A σ)).up
  have b := (m.valid (B σ)).down
  have x' := (d.valid (ST.x0 σ)).bill
  have y' := (d.valid (ST.y0 σ)).bill
  have hd := ST.δ_bound.1.le
  apply le_trans ((d.valid (interior_subset (ST.a σ))).bill.compare
    ((a.add b.half).add ((x'.add y').mul hd)) ?_)
  · rw [(a.add b.half).tranche_add ((x'.add y').mul hd), a.tranche_add b.half,
      tranche_half hp0, Flow.tranche_mul,x'.tranche_add y']
    exact add_le_add (add_le_add (a.finite_ceiling m.pos hp0)
      (by gcongr; exact b.finite_ceiling m.neg (by positivity)))
      (mul_le_mul_of_nonneg_left (add_le_add (d.room (ST.x0 σ) _ hp0)
        (d.room (ST.y0 σ) _ hp0)) hd)
  · intro t ht
    have tt := ht.2.trans hp
    have lo := d.trade.capped (show |t| ≤ p by rwa [abs_of_pos ht.1])
    have hi := d.trade.boosted ht.1.le tt
    have b' := d.bridge ht.1.le
    unfold Book.down at *
    rw [Book.bill]
    linarith

def safety (σ : Bool) (Y : Book) (e : Form Test₂) :=
  subsidy σ Y + 1 + ST.δ *
    (e (x σ+dummy) (x σ+dummy) + e (y σ) (y σ) - 2*e (A σ) (A σ))

lemma bound (hp : 0 ≤ p) (he : ε ≤ 1) :
    d.s.w (A σ) ≤ 2 * safety σ Y e := by
  have x' := d.legal.net_add ST.cone (ST.x0 σ) (ST.y0 σ)
  have y' := d.legal.net_add ST.cone (ST.y0 σ) (ST.x0 σ)
  rw [add_comm (y σ)] at y'
  rw [d.fixed, ← A] at x' y'
  unfold safety
  linarith [d.tail,d.cap m hp le_rfl,
    mul_le_mul_of_nonneg_left (add_le_add x' y') ST.δ_bound.1.le,
    mul_le_mul_of_nonneg_right ST.δ_bound.2 (d.legal.w_pos (A σ)),d.legal.w_pos (A σ)]

end Desk

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
