module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Crescent
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.WheelTint
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.FanColor

/-!
# Matching geometry: unary and filled widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Mandate Filter _root_.Topology

set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I}
  {P : Site l y} {j : Jubilee P} {r : Cab M P} {a : Staff M}

def plain (j : Jubilee P) (w : ℚ) :=
  P.polar P.X ((w : ℝ) • j.L.wx)

def leftRate (j : Jubilee P) (w : ℚ) :=
  S.clock.lenRR 0 (plain j w)

def window (j : Jubilee P) (r : Cab M P) (a : Staff M) :=
  (r.till j.H false j.X).deposit.Window (a.x.wharf (r.station P.X))

private lemma white {F : Face} {x : Qty} (h : F.White x) {w : ℚ} (hw : 0 < w) :
    F.White (w • x) where
  supports := by
    intro i hi
    simp [h.supports i hi]
  nonneg i := mul_nonneg hw.le (h.nonneg i)
  positive t ht :=
    let ⟨k,hk⟩ := h.positive t ht
    ⟨k,mul_pos hw hk⟩

lemma leftRate_result [Teller.Deposit.BillingLaw] (hp : P.Good) (h : j.L.Weak)
    (win : window j r a) (hon : j.e.P.Honest)
    {w : ℚ} (hw : 0 < w) :
    (j.portCaller r a).fee.Quote
      (xst (j.port r a)) (w • step (j.port r a)) 0 (leftRate j w) ∧
    0 ≤ leftRate j w := by
  let D := (r.till j.H false j.X).deposit
  let x := w • step (j.port r a)
  unfold window at win
  have wx : P.X.White x := white (h.white_x hp) hw
  have here : (r.station P.X).here x = (w:ℝ) • j.L.wx := by
    funext i
    change ((w * P.X.extend j.L.hx i : ℚ) : ℝ) = _
    rw [Face.extend_val, Rat.cast_mul]
    rfl
  have e : D.orchard.gross (D.q.ink x) = leftRate j w := by
    change j.e.P.O.gross
      ((r.period j.e.P false).paint ((r.station P.X).here x)) = _
    erw [hon.gross, r.period_polar hp, here]
    rfl
  rw [← e]
  refine ⟨?_, win.ready.sound.gross_nonneg (win.whole.extensive x wx).wide⟩
  have q := win.bills.quote (win.honest.live_white wx) rfl
  change D.office.duo.Quote _ _ _
    (D.q.W⁻¹ * (D.q.W * D.orchard.gross (D.q.ink x))) at q
  rw [inv_mul_cancel_left₀ win.ready.window.ne'] at q
  exact q

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ClockData PeakWidth

/-- Peak price formula at all live queries. -/
def Spread (j : Jubilee P) (r : Cab M P) (a : Staff M) :=
  let v := j.arena r a.z
  ∀ x b, v.head.live x b →
    let c := PeakWidth.raw P.s.w
      (j.prices.pigment (qr (v.m.Q.width (v.head.label x b))))
    (∀ k, ((j.envelope r a.z).office k).duo.Quote v.st x b c) ∧ 0 ≤ c

variable {L t w : ℚ}

private def joint (j : Jubilee P) (L t w : ℚ) : Qty :=
  (w + L*t) • P.X.extend j.L.hx + (L*t) • P.Y.extend j.L.hy

private lemma supports : P.F.supports (joint j L t w) := by
  intro i hi
  have x : i ∉ P.X := fun h => hi (P.left h)
  have y : i ∉ P.Y := fun h => hi (P.right h)
  simp [joint, Face.extend_apply, x, y]

private lemma clears (h : j.L.Weak) (hL : j.L.C < L) (ht : 0 < t) (hw : 0 < w)
    (i : P.F) :
    t * j.m.overhead i ≤ joint j L t w i ∧
    (0 < j.m.overhead i → t * j.m.overhead i < joint j L t w i) := by
  let x := P.X.extend j.L.hx i
  let y := P.Y.extend j.L.hy i
  have hx : 0 ≤ x := Face.extend_nonneg h.nn_x _
  have hy : 0 ≤ y := Face.extend_nonneg h.nn_y _
  have o : j.m.overhead i = j.L.C * (x+y) := rfl
  have e : joint j L t w i = w*x + t*L*(x+y) := by
    change (w + L*t)*x + (L*t)*y = _
    ring
  rw [e,o, ← mul_assoc]
  have k := mul_lt_mul_of_pos_left hL ht
  have le := le_add_of_nonneg_left (a := t * L * (x + y)) (mul_nonneg hw.le hx)
  refine ⟨(mul_le_mul_of_nonneg_right k.le (add_nonneg hx hy)).trans le, fun pos => ?_⟩
  exact (mul_lt_mul_of_pos_right k (pos_of_mul_pos_right pos h.pos.le)).trans_le le

def span (j : Jubilee P) (w L : ℚ) (u : ℝ) :=
  plain j w + ((L : ℝ)*u) • j.L.total

private lemma polar :
    P.feather.horiz (qr (P.F.pack (joint j L t w))) = span j w L t := by
  have id : P.F.pack (joint j L t w) =
    (w+L*t) • P.X.extendTo P.F j.L.hx + (L*t) • P.Y.extendTo P.F j.L.hy := rfl
  rw [id,map_add,map_smul,map_smul,← Face.extendTo_qr,← Face.extendTo_qr,
      ← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ (L*t),
      map_add,map_smul,map_smul,P.polar_extend P.left,P.polar_extend P.right]
  unfold span plain Layout.total
  rw [Rat.cast_add,Rat.cast_mul, add_smul,map_smul,add_assoc,smul_add]
  rfl

def rightRate (j : Jubilee P) (w L t : ℚ) :=
  S.clock.contact P.s.w
    (S.clock.signed (S.clock.span (span j w L t))) t

lemma rightRate_result (h : j.L.Weak) (hL : j.L.C < L) (ht : 0 < t) (hw : 0 < w)
    (route : j.Route) (cost : Spread j r a) :
    (∀ k, ((j.envelope r a.z).office k).duo.Quote (j.arena r a.z).st
      (filled (j.port r a) (j.starboard r a) L t w) (yaw (j.arena r a.z) t)
      (rightRate j w L t)) ∧ 0 ≤ rightRate j w L t := by
  let v := j.arena r a.z
  have g := route.barometric
  have live : v.head.live (joint j L t w) (yaw v t) := by
    refine g.mount.live_climb_sparse supports ?_ ?_ ?_
    · simpa using ht
    · intro i; simpa using (clears h hL ht hw i).1
    · intro i pos; simpa using (clears h hL ht hw i).2 pos
  have e :
      rightRate j w L t =
      PeakWidth.raw P.s.w
        (j.prices.pigment (qr (j.m.Q.width
          ((j.m.head v.U).label (joint j L t w) (j.m.climb (Sway.const v.U t)))))) := by
    rw [j.m.label_climb,Sway.limit_const,Counter.width_hor, ← j.m.nominal_qr,
      g.paint, PeakWidth.raw, Feather.paint_total, Feather.paint_ap, polar]
    rfl
  rw [e]
  exact cost _ _ live

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
