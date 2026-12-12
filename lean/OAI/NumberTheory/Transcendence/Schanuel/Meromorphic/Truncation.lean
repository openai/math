module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.LocalBounds
import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.MatrixBounds
import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Coefficients
import OAI.NumberTheory.Transcendence.Curves.Taylor.Disk

/-! # Local cost of the Taylor-truncated gate -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build

universe u

open Curves PowerSeries Places Real

variable {L : Line ℚ} {A : Cover L} {Z : Type u}
variable {v : Place} {b c h : ℝ} {M : ℕ}

/-- Sections used in our gates. -/
def wing (A : Cover L) : (Fin A.deg ⊕ Fin A.deg) → A :=
  Sum.elim (A.traceDual A.basis) A.basis

/-- Input estimates at one end of the step.
`h` is the local cost per Taylor order; `b` a surcharge
allowed more dependence on the cover. -/
structure Spot (v : Place) (P : Vertex A Z) (h b : ℝ) : Prop where
  fee : v.a ≤ h
  z : v.abv P.z ≤ exp h
  slope : v.abv P.slope ≤ exp h
  slots (i) (x : P.Sheets) (n : ℕ) :
    v.abv (x.val (A.hasse n (wing A i))) ≤ exp (b+n*h)
  deg : v.a * A.deg ≤ b
  inv : v.log ((A.deg : ℂ)⁻¹) ≤ b

variable {P Q : Vertex A Z}
namespace Spot

lemma nonneg (p : Spot v P h b) : 0 ≤ h := v.a_nonneg.trans p.fee

lemma surcharge (p : Spot v P h b) : 0 ≤ b :=
  (mul_nonneg v.a_nonneg (Nat.cast_nonneg _)).trans p.deg

lemma mono (p : Spot v P h b) {h' b'} (hh : h ≤ h') (hb : b ≤ b') : Spot v P h' b' where
  fee := p.fee.trans hh
  z := p.z.trans (exp_le_exp.mpr hh)
  slope := p.slope.trans (exp_le_exp.mpr hh)
  slots i x n := (p.slots i x n).trans (by gcongr)
  deg := p.deg.trans hb
  inv := p.inv.trans hb

lemma abv_lift (p : Spot v P h b) (x : P.Sheets) (w) (i n : ℕ) :
    v.abv (coeff n (lift P.toPoint x P.path 0 (A.hasse i (wing A w)))) ≤
      exp (b+3*(n+i)*h) := by
  rw [lift_coeff, Cover.hasse_hasse, map_mul x.val, map_natCast]
  refine (v.mul_le (power_le p.slope _) (v.mul_le (choose_le ..) (p.slots _ _ _))).trans ?_
  rw [exp_le_exp, Nat.cast_add]
  linarith [mul_nonneg (Nat.cast_nonneg i) p.nonneg,
    mul_le_mul_of_nonneg_left p.fee (show (0:ℝ) ≤ n+i by positivity)]

lemma safe_seat (p : Spot v P h b) (q : Spot v Q h b)
    (M K : ℕ) (x : P.Sheets) (w) (j : ℕ) {i : ℕ} (hi : i ≤ K) :
    Safe v M (b+3*(M+K)*h + 4*j*h)
      (seat (lift P.toPoint x P.path 0) (wing A w) (taylorSeries 0 Q.path) j i) := by
  induction j generalizing i with
  | zero =>
    rw [seat_base]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    intro n hn
    have := p.nonneg
    exact (p.abv_lift _ _ _ _).trans (by gcongr)
  | succ j ih =>
    rw [seat_rec, lift_t, mul_sub]
    have r := ((ih hi).mul_path p.z p.slope).sub ((ih hi).mul_path q.z q.slope)
    refine (Safe.add ?_ r).mono ?_
    · split
      · exact (ih (by omega)).mono (by linarith [p.nonneg,v.a_nonneg])
      · exact Safe.zero
    · push_cast
      linarith [p.fee]

lemma safe_seat' (p : Spot v P h b) (q : Spot v Q h b)
    (M D : ℕ) (x : P.Sheets) (w) {j i : ℕ} (hj : j ≤ 2*D) (hi : i ≤ 2*D) :
    Safe v M (b+20*(D+M)*h)
      (seat (lift P.toPoint x P.path 0) (wing A w) (taylorSeries 0 Q.path) j i) := by
  refine (p.safe_seat q M _ x w j hi).mono ?_
  have hj' : (j : ℝ) ≤ 2*D := by exact_mod_cast hj
  push_cast
  linarith [mul_le_mul_of_nonneg_right hj' p.nonneg, mul_nonneg (Nat.cast_nonneg D) p.nonneg,
    mul_nonneg (Nat.cast_nonneg M) p.nonneg]

lemma fee_mul (p : Spot v P h b) (n : ℕ) : 0 ≤ v.a*n ∧ v.a*n ≤ h*n :=
  ⟨mul_nonneg v.a_nonneg (by positivity), mul_le_mul_of_nonneg_right p.fee (by positivity)⟩

lemma safe_curl (p : Spot v P h b) (q : Spot v Q h b)
    (M D : ℕ) (j i : Fin D) (x : P.Sheets) (y : Q.Sheets) :
    Safe v M (3*b+50*(D+M)*h) (curl P Q D j i x y) := by
  have hj : j.val ≤ 2*D := by omega
  have hi : i.val ≤ 2*D := by omega
  simp only [curl, join, lift_t]
  have t := Safe.sum (s := Finset.univ) fun w _ =>
    Safe.sum (s := Finset.range (2*D)) fun r hr =>
      (p.safe_seat' q M D x (.inl w) hj (Finset.mem_range.mp hr).le).mul
        (q.safe_seat' p M D y (.inr w) (Finset.mem_range.mp hr).le hi)
  simp only [Finset.card_range, Finset.card_univ, Fintype.card_fin, wing,
    Sum.elim_inl, Sum.elim_inr, Nat.cast_mul, Nat.cast_ofNat] at t
  exact t.mono (by linarith [p.deg,p.fee_mul M,p.fee_mul D])

open MatrixHeight
variable [Fintype Z] [DecidableEq Z]

lemma trip_coeff_pays (p : Spot v P h b) (q : Spot v Q h b)
    (D M : ℕ) {n : ℕ} (hn : n ≤ M) :
    LocalBound v (6*b+60*(D+M)*h) ((trip P Q D M).map fun r => r.coeff n) := by
  let c := v.log ((A.deg : ℂ)⁻¹) +
    (2*log A.deg * v.a + (3*b+50*(D+M)*h))
  refine (pays_blocks (b := c) (fun i j => ?_)).mono ?_
  · let f x y := coeff n (curl P Q D j i x y)
    have e : ((trip P Q D M).map fun r => r.coeff n).submatrix (Prod.mk i) (Prod.mk j) =
        mix P.toPoint Q.toPoint f :=
      Matrix.ext fun a d => trip_coeff P Q D M hn (i,a) (j,d)
    rw [e]
    exact pays_mix _ _ _ fun x y => p.safe_curl q M D j i x y n hn
  · dsimp [c]
    linarith [p.inv,p.deg,p.fee_mul D,p.fee_mul M,
      mul_le_mul_of_nonneg_left (log_nat A.deg) v.a_nonneg]

lemma pays (p : Spot v P h b) (q : Spot v Q h b) (D M : ℕ) :
    LocalPolyBound v M (6*b+100*(D+M)*h) (trip P Q D M) := by
  refine (LocalPolyBound.of_coeff (trip_degree P Q D M)
    (fun _ => p.trip_coeff_pays q D M)).mono le_rfl ?_
  linarith [mul_le_mul_of_nonneg_left (log_succ M) v.a_nonneg,
    p.fee_mul D,p.fee_mul M]

end Spot
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Build
