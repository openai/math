module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde.SondeAct
public import OAI.NumberTheory.Langlands.SessionFrame
public import OAI.NumberTheory.Langlands.Panel.Session.SessionAPI
import OAI.NumberTheory.Langlands.Panel.Session.SessionEval

/-!
# Macro frame support

The helper pages read scalar stripe lines after adding to the
common x-prefix; the lows read scalar stripe cohyperplanes after
adding to a different common x-prefix. All labels perturb the
standard basis only by multiples of p.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde

open Geometry.Langlands
open Sight ArithmeticGeometry.Langlands.Adic EN _root_.Filter Blocks
open scoped _root_.Topology

attribute [local instance] CutRepAPI.complete

variable [Env] {p : ℕ} [Fact p.Prime] {B : Blocks p} {t : Run} {J : ℕ} {i : Fin B.r}
variable (S : Sonde B t J i) {u : ℕ → PosReal}

section
variable [Panel.Session.API] [Panel.Session.FrameAPI]

namespace Act

open ArithmeticGeometry.Langlands

variable {S} (A : S.Act u)

private lemma support (dir : StairSide) {d : ℕ → ℕ} {δ : B.X → ℕ → Type}
    [∀ j n, Finite (δ j n)]
    (s : ∀ n, Stripe (S.Page n) (Unit → Canister p B.X (d n)))
    (r : ∀ j n, δ j n → B.X → ℤ_[p])
    {H : ∀ j, A.P.Layouts (δ j)} (hH : ∀ j, A.P.Clean (H j))
    {z : ∀ j n, δ j n → S.point n} (hz : ∀ j, A.P.Calm (z j))
    {y : A.P.Flag}
    (hy : coneAdd (A.P.book (fun n => (dir.finish (s n)).point)) y =
      A.P.book (fun n => (dir.start (s n)).point))
    (hr : ∀ j n a k, (p : ℤ_[p]) ∣ r j n a k - (if k = j then 1 else 0))
    (h : ∀ j n a c,
      let b := (A.P.P n).book c
      coneAdd (b (z j n a)) (b (dir.start (s n)).point) =
        b ((s n).along dir (fun k => spool _ (r j n a k))).point) :
    FrameSupport (fun j => A.P.eval (H j) (z j)) y := by
  apply Panel.Session.FrameAPI.support A.P dir s H
    (fun j n a k => (r j n a k : ℚ_[p])) (k := fun _ => 0)
    _ (A.mild_read _) hH _ _ hy
  · simp
  · refine .of_forall fun n => ⟨fun j => Pi.single j 1,
      ⟨fun _ => by rw [Pi.norm_single, norm_one],
       fun k => ⟨Pi.single k 1, by rw [Pi.norm_single, norm_one, pow_zero], fun j => ?_⟩⟩,
      fun j a => ?_⟩
    · rw [single_dotProduct, one_mul, Pi.single_apply]
      split <;> rfl
    · rw [resChar_padic, zero_add, pow_one]
      refine (dist_pi_le_iff (by positivity)).mpr fun k => ?_
      obtain ⟨c,hc⟩ := hr j n a k
      have hn : ‖r j n a k - (if k = j then 1 else 0)‖ ≤ (p : ℝ)⁻¹ := by
        rw [hc, norm_mul, PadicInt.norm_p]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
      beta_reduce
      rw [dist_eq_norm, Pi.single_apply]
      by_cases h : k = j
      · rw [ite_eq_left h] at hn ⊢; exact hn
      · rw [ite_eq_right h] at hn ⊢; exact hn
  · intro j
    have hs := A.mild_read (fun n => dir.start (s n))
    rw [← A.P.spec.eval_book (hH j) hs]
    apply A.P.eval_add (hH j) (hz j) hs.calm (A.calm_read _)
    refine .of_forall fun n a c => ?_
    have he : Word.redVec (d n) (fun k => (r j n a k : ℚ_[p])) =
        fun k => spool (d n) (r j n a k) := by
      funext k
      exact Word.red_val (K := ℚ_[p]) (r j n a k)
    rw [he]
    exact h j n a c

public lemma support_high {y} (hy : coneAdd A.F y = A.base) :
    FrameSupport A.high y := by
  refine A.support .line (fun n => B.high (t.s n) J)
    (δ := fun j => S.hi j.1)
    (fun j n a k => (S.highLabel j.1 n a).a j.2 k)
    (fun j => A.clean_H _) A.calm_H ?_ ?_ ?_
  · simp only [StairSide.finish, high_full]
    exact hy
  · intro j n a k
    simpa only [Matrix.one_apply, Prod.mk.eta, eq_comm] using
      (S.highLabel j.1 n a).close j.2 k
  · intro j n a c
    exact ((S.highLabel j.1 n a).cord_fits (S.C.skins n) j.2).insert _

end Act

public lemma support_low : FrameSupport S.low S.here.L := by
  refine S.here.support .col (fun n => (S.C.skins n).lowStripe J)
    (δ := fun j => S.lo j.1)
    (fun j n a k => (S.lowLabel j.1 n a).c k j.2)
    (fun j => S.clean_O _) S.here.calm_O ?_ ?_ ?_
  · change coneAdd (S.P.book (fun _ => Reading.point ⊥)) _ = _
    simp_rw [Reading.point_bot]
    rw [S.P.book_zero, coneAdd_zero_left]
    rfl
  · intro j n a k
    simpa [Matrix.one_apply] using (S.lowLabel j.1 n a).close k j.2
  · intro j n a c
    exact ((S.lowLabel j.1 n a).cord_fits (S.C.skins n) j.2).pull _
end

namespace Act
variable {S} (A : S.Act u)

private lemma lowFee :
    Tendsto (fun n => (A.P.P n).rate * logCard (ReelDigit p (t.s n).kx))
      t.u.f (𝓝 t.xBits.val) :=
  (Run.Bits.fee p t.xBits _ (fun n => Run.card_digit p (t.s n).kx)).congr fun n => by
    rw [A.rate, mul_comm]
    rfl

private lemma fullFee (n) :
    (A.P.P n).rate * logCard (ReelDigit p (t.s n).b) = 1 := by
  rw [A.rate, mul_comm]
  exact t.ratio_unit p n

private lemma highFee :
    Tendsto (fun n => (A.P.P n).rate * logCard (ReelDigit p ((t.s n).b - (t.s n).kx)))
      t.u.f (𝓝 (1 - t.xBits.val)) :=
  (tendsto_const_nhds.sub A.lowFee).congr fun n => by
    rw [← A.fullFee n, ← mul_sub]
    simp_rw [logCard, reelCost, Nat.cast_sub (Stage.xle _)]
    rw [sub_mul]

omit [Env] in
private lemma log_x (k : ℕ) :
    logCard (Canister p B.X k) = B.r * B.s * logCard (ReelDigit p k) := by
  simp [logCard, Canister, Real.log_pow, Blocks.X]

private lemma energy_L (n) : (S.posL n).energy = logCard (Canister p B.X (t.s n).kx) := by
  have he := (S.C.skins n).fob_equip.comp (equipX (J := J) (s := t.s n))
  rw [posL, Reading.energy_point, Partn.mass, Partn.count_eq _ he.surjective]
  · rfl
  ext w v
  exact ((S.C.skins n).lowFull_same w v).symm

variable [Panel.Session.API]

public lemma opp : ConeOpposite A.F A.N :=
  A.P.book_opp A.mild_F A.mild_N (.of_forall fun n _ => (B.cordX (t.s n) J).opposite _)

variable [Panel.BookAPI]

public lemma full_energy : pairing A.F A.F = B.r * B.s := by
  have h : Tendsto (fun n => (A.P.P n).rate * (S.posF n).energy)
      t.u.f (𝓝 (B.r * B.s : ℝ)) := by
    refine tendsto_const_nhds.congr fun n => ?_
    rw [posF, Ripcord.energy_pos, ← logCard, log_x, mul_left_comm, A.fullFee, mul_one]
  rw [F, A.P.book_energy h, A.mass, one_mul]

private lemma L_energy : pairing A.L A.L = B.r * B.s * t.xBits.val := by
  have h : Tendsto (fun n => (A.P.P n).rate * (S.posL n).energy)
      t.u.f (𝓝 (B.r * B.s * t.xBits.val)) :=
    (A.lowFee.const_mul _).congr fun n => by rw [energy_L, log_x, mul_left_comm]
  rw [L, A.P.book_energy h, A.mass, one_mul]

private lemma pairHigh (j) : pairing (A.high j) A.F = 1 - t.xBits.val := by
  rw [F, ← A.P.spec.eval_book (A.clean_H j.1) A.mild_F,
    high, A.P.eval_pair_eq (A.clean_H _) (A.calm_H j) A.mild_F.calm A.highFee, A.mass, one_mul]
  refine .of_forall fun n a c => ?_
  rw [posH, posF, Book.pairing_of_le _ (Helper.cord_pos_le ..), Panel.book_rate,
    Ripcord.mass_pos, mul_assoc]
  rfl

public lemma high_bound [Panel.Session.FrameAPI] [CutRepAPI]
    {y} (hy : coneAdd A.F y = A.base)
    (he : pairing y y ≤ B.r * B.s * (1 - t.xBits.val)) :
    FrameBound (frameSum A.high) A.F (B.r * B.s * (1 - t.xBits.val)) :=
  (A.support_high hy).bound he (by simp [A.pairHigh, Blocks.X, mul_sub])

end Act

variable [Panel.Session.API] [Panel.BookAPI]

private lemma pairLow (j) : pairing (S.low j) S.here.N = t.xBits.val := by
  rw [Act.N, ← S.P.spec.eval_book (S.clean_O j.1) S.here.mild_N,
    low, S.P.eval_pair_eq (S.clean_O _) (S.here.calm_O j) S.here.mild_N.calm S.here.lowFee,
    S.here.mass, one_mul]
  refine .of_forall fun n a c => ?_
  rw [negO, negF, Book.pairing_neg_neg_of_le _ (Low.neg_ge ..), Panel.book_rate,
    Ripcord.energy_neg, mul_assoc]
  rfl

public lemma low_bound [Panel.Session.FrameAPI] [CutRepAPI] :
    FrameBound (frameSum S.low) S.here.N (B.r * B.s * t.xBits.val) :=
  S.support_low.bound S.here.L_energy.le (by simp [S.pairLow, Blocks.X])

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Sonde
