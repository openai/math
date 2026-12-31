module

public import OAI.NumberTheory.Langlands.LatticeModifications.Direction
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Reading
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import OAI.NumberTheory.Langlands.IsCharge

/-!
# Payments computed at a display

At the level of a single payer, the symbolic rules calculate scalar payments
of scripts by gluing from pieces via Euler differentiation.

Part of the charging interface for Papers 4–5.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab

/-- A display for calculating claims at one stage. -/
structure Register {σ : Type} {L : Lab σ} (d : Direction L) where
  home : Venue d.cone
  sp : d.desk.E → home.C.Obj → Prop

namespace Register

variable {σ : Type} {L : Lab σ} {d : Direction L}
  (R : Register d) (s : d.desk.Script)

open Classical in
/-- Polynomial-valued measurement. -/
def read : R.home.C.Obj → d.desk.Poly :=
  Classical.epsilon (d.desk.Reads R.home.C.triCat R.sp R.home.P.χ s)

theorem read_spec (h : ∃ f, d.desk.Reads R.home.C.triCat R.sp R.home.P.χ s f) :
    d.desk.Reads R.home.C.triCat R.sp R.home.P.χ s (R.read s) :=
  Classical.epsilon_spec h

/-- Payment charged on X, at the origin. -/
def pay (X : R.home.C.Obj) : ℂ := MvPolynomial.eval 0 (R.read s X)

/-- Validity of the calculator: can pay all sound scripts. The scalar support
is everything. Cheap claims are bounded even if paid at degenerate positions. -/
structure Valid (dim : ℕ) (T : Tariff) : Prop where
  direction : d.Valid
  bench : R.home.P.Bench dim
  top (X) : R.sp d.desk.top X
  laws : d.desk.Laws R.home.C.triCat R.sp R.home.P.χ
  reads {s : _} (hs : d.desk.Sound s) :
    d.desk.Reads R.home.C.triCat R.sp R.home.P.χ s (R.read s)
  bound {s : _} {t r y} (hc : d.Cheap s t r y) (X) :
    ‖R.pay s X‖ ≤ T.bill t r * (R.home.P.fare (ic y) X).m

namespace Valid

variable {R s} {dim : ℕ} {T : Tariff} (h : R.Valid dim T)
include h

theorem charge_read (hs : d.desk.Sound s) :
    IsCharge (C := R.home.C.triCat) (R.read s) :=
  fun _ _ _ => (h.reads hs).add (h.top _) (h.top _) (h.top _)

theorem charge_pay (hs : d.desk.Sound s) :
    IsCharge (C := R.home.C.triCat) (R.pay s) := by
  intro X Y Z e
  unfold pay
  rw [h.charge_read hs e, map_add]

theorem pay_piece (hs : d.desk.Sound s) {e a} (ha : (e, a) ∈ s)
    {X} (hx : R.sp e X) :
    R.pay s X = MvPolynomial.eval 0 (Euler.diff a (R.home.P.χ X)) := by
  rw [pay, (h.reads hs).piece ha X hx]

end Valid

end Register
end OAI.NumberTheory.Langlands.LatticeModifications
