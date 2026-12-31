module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pay
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Lens.Squares
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RadixOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.Data.EReal.Operations

/-!
# From asymptotic richness to exact fee bounds

Abstract endgame of the change-of-width argument.

* Given asymptotic scalar-slot radix losses matching the rate in the
  affine fee on slots, we deduce concentration at the radix prime
  throughout. Thus `Shuttle` to every coprime station.
* Then, given an asymptotic loss lower bound for a family of relative
  emitter cuts, we get the corresponding lower bound on the change in
  relative height throughout.
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter

variable {R : Arith} {K : Sky} {S : Seat R K} {F : Profile K.G}
variable {C : R.Bundle} {p q r : Nat.Primes} {x w : ℝ}

namespace Priced
variable (f : S.Priced C F) (s : S.Valid) (g : S.Generic)
include f s g

theorem gauge (hp : S.Station p) (hq : q ∈ S.t.uses) (hx : F.mass < x) :
    Lens.Gauge x (F.moment*C.rank) (S.toll C F p q) where
  low _ _ _ _ := hp.toll_nonneg ..
  high h k _ _ := f.pays_single g hq (hx.trans_le h) k hp ..
  triangle h i j := hp.toll_rad_triangle s g hq
    (F.mass_nonneg.trans (hx.le.trans h)) i j
  grow _ _ _ _ _ i j := hp.toll_grow _ _ _ _ _ i j

theorem squares (hq : q ∈ S.t.uses) (hr : r ∈ S.t.uses) (ne : q ≠ r)
    (hx : F.mass < x) (lq : Lens.Rich x (F.moment*C.rank) (S.toll C F q q))
    (lr : Lens.Rich x (F.moment*C.rank) (S.toll C F r r)) :
    Lens.Squares x (F.moment*C.rank) (S.toll C F q q) (S.toll C F q r) (S.toll C F r r) where
  fst := f.gauge s g (s.station_used hq) hq hx
  thru := f.gauge s g (s.station_used hq) hr hx
  snd := f.gauge s g (s.station_used hr) hr hx
  rich₁ := lq
  rich₂ := lr
  both h k := f.pays_pair g hr (hx.trans_le h) k (s.station_used hq)
    (s.station_used hr) (s.phase.tape.places.coprime hq hr ne)
  square h i j e _ _ _ := (s.station_used hq).toll_square s g hq hr (hx.le.trans h) i j e

theorem shuttle (hq : q ∈ S.t.uses) (hr : r ∈ S.t.uses) (ne : q ≠ r)
    (hx : F.mass < x) (lq : Lens.Rich x (F.moment*C.rank) (S.toll C F q q))
    (lr : Lens.Rich x (F.moment*C.rank) (S.toll C F r r))
    (hp : S.Station p) (cp : (S.P.place q).Coprime (S.P.place p)) (h : x ≤ w) :
    S.Shuttle C q x w p F where
  gen := g
  station := hp
  use := hq
  broad := hx.le
  le := h
  carry a b := by
    have d := (f.squares s g hq hr ne hx lq lr).sharp h
      (r := (w-x)*(F.moment*C.rank) - S.toll C F p q x w a b)
      (fun i j => le_sub_iff_add_le.mpr
        (f.pays_pair g hq hx h (s.station_used hq) hp cp i j a b))
    rw [hp.toll_eq, hp.rk_sized g (hx.le.trans h)] at d
    apply eq_of_le_of_rk_ge (hp.rad_aper g hq (F.mass_nonneg.trans hx.le) h a b)
    rw [hp.rk_sized g hx.le]
    linarith only [d]

end Priced

/-- Skeleton of a family of relative cuts. -/
structure Ladder (S : Seat R K) (C : R.Bundle) (F : Profile K.G) (X Y : S.Ink C)
    (W : ℝ) : Prop where
  lower : S.Read C F Y
  fits {v} (hv : W < v) : X v ≤ S.slot C v F
  le {v} (hv : W < v) : Y v ≤ X v
  carries {q v w} (hq : q ∈ S.t.uses) (hv : W < v) (h : v ≤ w) :
    S.rad C q v w (X w) ≤ X v

namespace Ladder
variable {X Y : S.Ink C} {W k : ℝ}
variable (l : S.Ladder C F X Y W)
variable (s : S.Valid) (hq : q ∈ S.t.uses)
variable (hx : F.mass < x) (hw : W < w) (h : x ≤ w)
variable (hr : r ∈ S.t.uses) (hs : ∀ z, w ≤ z → S.Shuttle C r w z q F)
include l s hq hx hw h hr hs

private theorem repeat_step {t : ℕ → ℝ} (ht : t 0 = w)
    (step : ∀ n, w-x = t (n+1)-t n) (above : ∀ n, w ≤ t n)
    (n : ℕ) (a b) :
    S.loss C q q X Y x (t n) a b ≤ (n+1:ℝ) * S.loss C q q X Y x w a b := by
  have j := F.mass_nonneg.trans hx.le
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    have k := h.trans (above n)
    have e : t n ≤ t (n+1) := by linarith only [step n, h]
    have m := hw.trans_le (above n)
    have m' := m.trans_le e
    refine ((s.station_used hq).loss_rad_triangle s hq j k e (l.carries hq m e)
      (l.lower.rad hq hx k).le (l.le m) a b).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ (S.loss C q q X Y x w a b)]
    exact add_le_add
      (Shuttle.shift s hq (hs _ (above _)) j h k (step n)
        (l.fits m') ((l.le m').trans (l.fits m'))
        (l.carries hr hw (above _))
        (l.lower.rad hr (hx.trans_le h) (above _)) (l.lower.rad hr hx k).le a b)
      ih

theorem relative (rich : Lens.Rich x k (S.loss C q q X Y)) :
    S.ht C x (S.rad C q x w (X w)) + S.ht C w (Y w) + ↑((w-x)*k : ℝ) ≤
      S.ht C x (Y x) + S.ht C w (X w) := by
  rcases h.eq_or_lt with e | d
  · subst w
    rw [s.rad_self C hq (F.mass_nonneg.trans hx.le), sub_self, zero_mul, EReal.coe_zero,
      add_zero, add_comm]
  let t (n : ℕ) := w + n * (w-x)
  have pd := sub_pos.mpr d
  have a₁ : t 0 = w := by simp [t]
  have a₂ n : w-x = t (n+1)-t n := by unfold t; push_cast; ring
  have a₃ n : w ≤ t n := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) pd.le)
  have it : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const pd)
  refine EReal.add_le_of_forall_lt fun z hz y hy => ?_
  obtain ⟨c,cy,j⟩ := EReal.exists_between_coe_real hy
  have jc := EReal.coe_lt_coe_iff.mp j
  obtain ⟨n,b,hb⟩ := (it.eventually (rich (c / (w-x)) ((div_lt_iff₀' pd).mpr jc))).exists
  have u := (hb 0 b (by simp)).trans (l.repeat_step s hq hx hw h hr hs a₁ a₂ a₃ n 0 b)
  rw [show t n - x = (n+1:ℝ)*(w-x) by unfold t; ring,
    mul_assoc, mul_div_cancel₀ _ pd.ne'] at u
  have j := le_of_mul_le_mul_left u (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
  exact (add_le_add hz.le (cy.le.trans (EReal.coe_le_coe j))).trans
    ((hs _ le_rfl).gen.pays_one hq hx.le h (l.fits hw) (l.le hw)
      (l.lower.rad hq hx h) (s.station_used hq) 0 b)

end Ladder
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
