module

public import OAI.NumberTheory.ShaFiniteness.FS.Tilt

/-!
# Width transport

The forward integral action of nonnegative-cost powers becomes a
bundle isomorphism when modifying the target lattices by those powers.
This uses both the width pole budget and calibration of the whole plate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

namespace BAction

variable {C : Stage} {V : C.Obj} (P : BAction D V)

theorem vert_pow_left (q x) :
    Function.LeftInverse (P.vert (D.pow q (-x))) (P.vert (D.pow q x)) := by
  intro y
  rw [← Stage.Obj.Hom.mul_apply, ← P.vert_mul (D.rat_pow ..) (D.rat_pow ..), ← D.pow_add,
      neg_add_cancel, D.pow_zero, vert_one, Stage.Obj.Hom.one_apply]

theorem vert_pow_right (q x) :
    Function.RightInverse (P.vert (D.pow q (-x))) (P.vert (D.pow q x)) := by
  simpa [Function.RightInverse] using P.vert_pow_left q (-x)

end BAction

namespace Plate

variable (P : Plate D W s)

def capacity : ℝ := s.rate * P.obj.vol

theorem capacity_nonneg : 0 ≤ P.capacity := mul_nonneg s.rate_pos.le P.obj.vol_nonneg

theorem integral_id {w w'} (h : w ≤ w') :
    (P.can w).Integral (P.can w') P.obj.id := by
  simpa only [max_eq_right (sub_nonpos.mpr h), zero_mul] using P.fee_id w w'

theorem rational_id (w w') :
    (P.can w).Rational (P.can w') P.obj.id :=
  (P.fee_id w w').rational

/-- Finite degree in the slot, independent of width. -/
def Good (X : P.obj.Cut) : Prop := (P.can 0).Good X


variable {X Y : P.obj.Cut}

theorem good_can (w) : (P.can w).Good X ↔ P.Good X := by
  constructor <;> intro h
  · rw [← Stage.Obj.Hom.id_map X]; exact (P.rational_id w 0).map h
  · rw [← Stage.Obj.Hom.id_map X]; exact (P.rational_id 0 w).map h

theorem good_sep (w) : (P.sep w).Good X ↔ P.Good X :=
  (Bundle.good_modify _).trans (P.good_can _)

@[simp] theorem good_top : P.Good ⊤ := (P.can 0).good_top
@[simp] theorem good_bot : P.Good ⊥ := (P.can 0).good_bot

namespace Good
variable {P}
theorem can (h : P.Good X) (w) : (P.can w).Good X := (P.good_can w).mpr h
theorem sep (h : P.Good X) (w) : (P.sep w).Good X := (P.good_sep w).mpr h
theorem inf (h : P.Good X) (k : P.Good Y) : P.Good (X ⊓ Y) := (h.can 0).inf (k.can 0)
theorem sup (h : P.Good X) (k : P.Good Y) : P.Good (X ⊔ Y) := (h.can 0).sup (k.can 0)
end Good

abbrev twist (q : Nat.Primes) (x w : ℝ) := P.tilt w (D.fiber q) x

theorem deg_twist (h : P.Cal X) (q x w) :
    (P.twist q x w).deg X =
      (P.can w).deg X + ↑(-x * (s.rate * len X)) := by
  rw [P.deg_tilt_stable _ _ _ h.stable]
  simp [h.eq, ← Finset.sum_mul]


theorem mass_twist (q x w) :
    (P.twist q x w).mass = (P.can w).mass + -x * P.capacity := by
  apply Bundle.price_eq
  rw [P.deg_twist P.calibrated, WithBot.coe_add, Bundle.deg_top]
  rfl

theorem sends_twist (q x u) :
    (P.hot u (D.lift (D.pow q x))).Sends (P.base u) (P.tiltBases (D.fiber q) x u) := by
  by_cases hu : u ∈ D.fiber q
  · rw [Board.tiltBases, ite_eq_left hu]
    obtain rfl := (D.mem_fiber _ _).mp hu
    exact P.sends_shift u x _
  · rw [Board.tiltBases, ite_eq_right hu]
    exact P.pow_other u (Ne.symm ((D.mem_fiber _ _).not.mp hu)) x

private theorem forward (q) {x} (hx : 0 ≤ x) (w) :
    (P.can w).Integral (P.twist q x (w+x)) (P.vert (D.pow q x)) := by
  have h : (P.can w).Integral (P.can (w+x)) (P.vert (D.pow q x)) :=
    P.fee_pow q _ _ _ hx le_rfl
  refine Bundle.Integral.modify_right (A := P.can w) (B := P.can (w+x))
    (P.tiltBases (D.fiber q) x) (P.tiltBases_fin (D.fiber q) x) h ?_
  intro u
  have g : (P.can w).Sync (P.can (w+x)) (P.vert (D.pow q x)) u _ :=
    P.sync (D.rat_lift (D.rat_pow ..)) w (w+x) u
  rw [g.hot]
  exact P.sends_twist q x u


private theorem mass_forward {x : ℝ} (hx : 0 ≤ x) (w) :
    (P.can (w+x)).mass = (P.can w).mass + x * P.capacity := by
  apply le_antisymm
  · have e := ((P.fee_id (w+x) w).inverse (g := P.obj.id)
      (fun _ => rfl) (fun _ => rfl)).nonneg
    rw [add_sub_cancel_left, max_eq_left hx] at e
    unfold capacity; linarith
  · let q : Nat.Primes := ⟨2,Nat.prime_two⟩
    have e := (Bundle.Fee.inverse (P.forward q hx w)
      (P.vert_pow_left q x) (P.vert_pow_right q x)).nonneg
    rw [P.mass_twist] at e
    linarith

theorem mass_width (w w') :
    (P.can w').mass = (P.can w).mass + (w'-w) * P.capacity := by
  rcases le_total w w' with h|h
  · simpa using P.mass_forward (sub_nonneg.mpr h) w
  · have e := P.mass_forward (sub_nonneg.mpr h) w'
    rw [add_sub_cancel] at e
    rw [e]
    ring

theorem mass_twist_add (q x w) : (P.twist q x (w+x)).mass = (P.can w).mass := by
  rw [P.mass_twist, P.mass_width w]
  ring


theorem integral_twist (q x w) :
    (P.can w).Integral (P.twist q x (w+x)) (P.vert (D.pow q x)) := by
  rcases le_total 0 x with hx | hx
  · exact P.forward q hx w
  have i : (P.can (w+x)).Integral (P.can w) (P.vert (D.pow q (-x))) :=
    P.fee_pow q _ _ _ (neg_nonneg.mpr hx) (by linarith)
  have j : (P.twist q x (w+x)).Integral (P.can w) (P.vert (D.pow q (-x))) := by
    refine Bundle.Integral.modify_left (A := P.can (w+x)) (B := P.can w)
      (P.tiltBases (D.fiber q) x) (P.tiltBases_fin (D.fiber q) x) i ?_
    intro u
    by_cases hu : u ∈ D.fiber q
    · rw [Board.tiltBases, ite_eq_left hu]
      obtain rfl := (D.mem_fiber _ _).mp hu
      rw [(P.sync_power u (w+x) w (-x)).hot]
      exact fun _ h => h
    · rw [Board.tiltBases, ite_eq_right hu]; exact (i.specialize u).sends
  exact j.inverse (P.vert_pow_right q x) (P.vert_pow_left q x) (P.mass_twist_add ..).ge

theorem inverse_twist (q x w) :
    (P.twist q x (w+x)).Integral (P.can w) (P.vert (D.pow q (-x))) :=
  (P.integral_twist q x w).inverse (P.vert_pow_left q x) (P.vert_pow_right q x)
    (P.mass_twist_add ..).le


theorem deg_twist_map (q x w) (X : P.obj.Cut) :
    (P.twist q x (w+x)).deg ((P.vert (D.pow q x)).map X) = (P.can w).deg X :=
  (P.integral_twist q x w).map_iso (P.inverse_twist q x w)
    (P.vert_pow_left q x) (P.vert_pow_right q x) X

theorem deg_width (hx : P.Cal X) (w w') :
    (P.can w').deg X = (P.can w).deg X + ↑((w'-w) * (s.rate * len X)) := by
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  rw [← P.deg_twist_map q (w'-w) w, add_sub_cancel,
    hx.stable.pow, P.deg_twist hx,
    add_assoc, ← WithBot.coe_add, neg_mul, neg_add_cancel, WithBot.coe_zero, add_zero]

theorem deg_width_modify (hx : P.Cal X) (w w') (L : P.Bases)
    (h : ∀ᶠ u in Filter.cofinite, L u = P.base u) :
    ((P.can w').modify L h).deg X =
      ((P.can w).modify L h).deg X + ↑((w'-w) * (s.rate * len X)) := by
  rw [Bundle.deg_modify, Bundle.deg_modify, P.deg_width hx w w', add_right_comm]
  rfl

theorem price_width (hx : P.Cal X) (hg : P.Good X) (w w') :
    (P.can w').price X = (P.can w).price X + (w'-w) * (s.rate * len X) := by
  apply Bundle.price_eq
  rw [P.deg_width hx w w', (hg.can w).price, WithBot.coe_add]


theorem price_width_modify (hx : P.Cal X) (hg : P.Good X) (w w') (L : P.Bases)
    (h : ∀ᶠ u in Filter.cofinite, L u = P.base u) :
    ((P.can w').modify L h).price X =
      ((P.can w).modify L h).price X + (w'-w) * (s.rate * len X) := by
  have g : ((P.can w).modify L h).Good X := (Bundle.good_modify _).mpr (hg.can w)
  apply Bundle.price_eq
  rw [P.deg_width_modify hx w w', g.price, WithBot.coe_add]

theorem rational_pow (q x w) :
    (P.can w).Rational (P.can w) (P.vert (D.pow q x)) := by
  have h : (P.can w).Rational (P.can (w+x)) (P.vert (D.pow q x)) :=
    (Bundle.rational_modify_iff (P.can w) (P.can (w+x))
      (h := Filter.Eventually.of_forall fun _ => rfl)
      (i := P.tiltBases_fin (D.fiber q) x)).mp (P.integral_twist q x w).rational
  exact (P.rational_id (w+x) w).comp h

theorem Good.map_pow {P : Plate D W s} {X} (hx : P.Good X) (q x) :
    P.Good ((P.vert (D.pow q x)).map X) :=
  (P.rational_pow q x 0).map hx


/-- Translating both width parameters preserves an upper bound on the pole. -/
theorem fee_shift (Q : Plate D W t) {f w w' k}
    (hi : P.Inter Q.toBoard f)
    (hf : (P.can w).Fee (Q.can w') f k)
    (hs : ∀ u, ∃ g, (P.can w).Spec (Q.can w') f u g)
    (x : ℝ) : (P.can (w+x)).Fee (Q.can (w'+x)) f k := by
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have e : (P.twist q (-x) w).Fee (Q.twist q (-x) w') f k :=
    (hi.fee_tilt (fun u _ => hs u)).mpr hf
  have a := P.integral_twist q (-x) (w+x)
  have b := Q.inverse_twist q (-x) (w'+x)
  rw [add_neg_cancel_right] at a b
  have ee := b.comp_fee (e.comp_integral a)
  rw [hi] at ee
  have eq : (Q.vert (D.pow q (- -x))).comp ((Q.vert (D.pow q (-x))).comp f) = f :=
    Stage.Obj.Hom.ext fun z => Q.vert_pow_left q (-x) (f z)
  rwa [eq] at ee

end Plate
end OAI.NumberTheory.ShaFiniteness
