module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Voices
public import OAI.NumberTheory.Langlands.Tile.Twin
import OAI.NumberTheory.Langlands.Traffic

/-! Low-high contact on a good edge block. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
open Panel _root_.Filter Vertical _root_.NumberField Real
open scoped Topology

namespace Record

open ArithmeticGeometry.Langlands Combinatorics.Langlands

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {A : ArrayPair F E} (R : Record A)

def flip (i) : Bool → Equiv.Perm (A.Ω (R.n i))
  | false => Equiv.refl _
  | true => Equiv.prodComm ..

def chair (i) (b : Bool) : Exhibit (A.Box (R.n i)) (A.Ω (R.n i)) :=
  ⟨_, R.flip i b⟩

lemma put_reg {i} (b) (x) :
    ((R.reg b).e i).put x = (x.prod 0).comap (R.flip i b) := by
  have he : (R.reg b).e i = (Exhibit.plain _).comp (R.chair i b) := by cases b <;> rfl
  rw [he, Exhibit.put_comp, Exhibit.put_plain]
  rfl

private def move (i) (b d : Bool) (z : 𝓞 E) : Equiv.Perm (A.Ω (R.n i)) :=
  (R.flip i b).symm.trans ((A.scalar (R.n i) z).trans (R.flip i d))

private def sign (b d : Bool) (z : 𝓞 E) : 𝓞 E :=
  if b = d then 1 else if b then 0 else z

private lemma move_add (i b d z x y) :
    (R.move i b d z (x+y)).1 = (R.move i b d z x).1 + (R.move i b d z y).1 := by
  cases b <;> cases d <;> simp [move, flip, ArrayPair.scalar, ArrayPair.slide, smul_add,
    add_add_add_comm]

private lemma move_zero (i b d z x) :
    (R.move i b d z (x, 0)).1 = A.dip (R.n i) (sign b d z) • x := by
  cases b <;> cases d <;> simp [move, flip, ArrayPair.scalar, ArrayPair.slide, sign]

private lemma move_comap (i b d z) (p : BookPoint (A.Ω (R.n i))) :
    (p.comap (R.move i b d z)).comap (R.flip i b) =
      (p.comap (R.flip i d)).comap (A.scalar (R.n i) z) := by
  cases b <;> rfl

private def noise (o p : Cut) (i : ℕ) : ℝ :=
  digitLoss (A.Ω (R.n i)) + ((R.tile o i).loss + (R.tile p i).loss)

private def volume (q : Bool) (i : ℕ) : ℝ := log (Nat.card ((A.s q).Tape (R.n i)))

private def hiss (o p : Cut) (i : ℕ) : ℝ :=
  R.noise o p i + sqrt (R.noise o p i * R.volume o.pre i)

private lemma bound {K} (hw : Tile.Twin.{0} K) (o p : Cut) (i b d t g r s z)
    (Q : R.S.C i) :
    let B := (R.S.P i).book Q
    let α := A.dip (R.n i) (sign b d z)
    |pairing (B (R.xCell o b t i r)) (B ((R.yCell p d g i s).comap (A.scalar (R.n i) z))) +
      B.rate * (R.tile o i).gain (R.tile p i) (α * (R.yvec g i s ⬝ᵥ R.xvec t i r))| ≤
      K * B.rate * R.hiss o p i := by
  intro B α
  have a := hw (B.relabel (R.flip i b)) (R.tile o i) (R.tile p i) (R.move i b d z) α
    (c := R.xvec t i r) (r := R.yvec g i s)
    ((R.sparse i Q).relabel _) (R.move_add i b d z) (R.move_zero i b d z)
    ((A.primitive_col ..).map _) (A.primitive_row ..)
  simp only [Book.left_apply, Book.relabel_apply, Book.rate_relabel, R.move_comap,
    show Nat.card Unit = 1 from Nat.card_unique, Nat.cast_one, one_mul, mul_one] at a
  rw [xCell, put_reg, yCell, put_reg]
  exact a

private lemma digit_small :
    Tendsto (fun i => speed (R.n i) * digitLoss (A.Ω (R.n i))) U.f (𝓝 0) := by
  let d (q) := (resChar (A.s q).K).val
  let m := max (d true) (d false)
  have hmax (n : ℕ) : digitMax (A.Ω n) ≤ m := by
    have hd (q) := (resChar (A.s q).K).property
    refine digitMax_le ((hd true).pos.trans_le (le_max_left ..)) fun p hp h => ?_
    have c (q) : Nat.card ((A.s q).Tape n) = (d q) ^ ((A.s q).prec n * absDegree (A.s q).K) := by
      rw [Nat.card_eq_fintype_card]
      exact Word.card ..
    rw [Nat.card_prod, ← sq, Nat.card_fun, Nat.card_fun, Nat.card_pi] at h
    have h' := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))
    rw [Fintype.prod_bool, c, c] at h'
    rcases hp.dvd_mul.mp h' with h' | h'
    · exact (Nat.le_of_dvd (hd true).pos (hp.dvd_of_dvd_pow h')).trans (le_max_left ..)
    · exact (Nat.le_of_dvd (hd false).pos (hp.dvd_of_dvd_pow h')).trans (le_max_right ..)
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp R.large
  have hs : Tendsto (fun i => speed (R.n i) * R.n i ^ 2) U.f atTop := by
    refine (hnat.atTop_div_const log2_pos).congr' ?_
    filter_upwards [R.large.eventually (eventually_gt_atTop 0)] with i hi
    dsimp [speed]
    have := log2_pos
    have : 0 < (R.n i : ℝ) := by exact_mod_cast hi
    field_simp
  have ht : Tendsto (fun i => speed (R.n i) * (1 + 2 * log (R.n i) + log m)) U.f (𝓝 0) := by
    simpa [mul_add, mul_left_comm (speed _) 2, Function.comp_def] using
      (R.slow.add (((speed_log_pow 1).comp R.large).const_mul 2)).add (R.slow.mul_const (log m))
  have hp := (R.large.eventually (eventually_gt_atTop 0)).mono fun i hi => speed_pos hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hp.mono fun i hi => mul_nonneg hi.le (zero_le_one.trans (one_le_digitLoss _))) ?_
  obtain ⟨L,hL⟩ := (R.slow.add R.cap_Ω).isBoundedUnder_le
  change ∀ᶠ i in U.f, speed (R.n i) + _ ≤ L at hL
  filter_upwards [hp, hL, hs.eventually (eventually_ge_atTop L)] with i hi he hw
  apply mul_le_mul_of_nonneg_left _ hi.le
  refine add_le_add (add_le_add le_rfl ?_) (log_le_log
    (by exact_mod_cast digitMax_pos _) (by exact_mod_cast hmax (R.n i)))
  have hlog : 0 ≤ log (Nat.card (A.Ω (R.n i))) :=
    log_nonneg (by exact_mod_cast Nat.card_pos)
  have h₀ : 1 + log (Nat.card (A.Ω (R.n i))) ≤ (R.n i : ℝ)^2 := by
    rw [R.rate] at he
    apply le_of_mul_le_mul_left _ hi
    rw [mul_add, mul_one]
    exact he.trans hw
  simpa [log_pow] using log_le_log (by linarith) h₀

private lemma hiss_small (o p : Cut) :
    Tendsto (fun i => speed (R.n i) * R.hiss o p i) U.f (𝓝 0) := by
  have hp := (R.large.eventually (eventually_gt_atTop 0)).mono fun i hi => speed_pos hi
  have h (t : Cut) : Tendsto (fun i => speed (R.n i) * (R.tile t i).loss) U.f (𝓝 0) := by
    have ht := R.slow.mul_const (log (A.s t.pre).code.carry)
    rw [zero_mul] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (hp.mono fun _ hi => mul_nonneg hi.le (Tile.loss_nonneg _))
      (hp.mono fun _ hi => mul_le_mul_of_nonneg_left (A.loss t _) hi.le)
  have hn : Tendsto (fun i => speed (R.n i) * R.noise o p i) U.f (𝓝 0) := by
    simpa [noise, mul_add] using R.digit_small.add ((h o).add (h p))
  have hv : Tendsto (fun i => speed (R.n i) * R.volume o.pre i) U.f (𝓝 1) := R.cap _
  have ht := hn.add (hn.mul hv).sqrt
  rw [zero_mul, sqrt_zero, add_zero] at ht
  refine ht.congr' (hp.mono fun i hi => ?_)
  rw [mul_mul_mul_comm _ (R.noise o p i), sqrt_mul (mul_nonneg hi.le hi.le),
    sqrt_mul_self hi.le, ← mul_add]
  rfl

private lemma lower {W G K s h l a y β D V m : ℝ}
    (hs : 0 < s) (hl : 0 ≤ l) (he : s * m = 1)
    (hg : G ≤ m + a * (β * y) + D - V)
    (hb : |W + l * s * G| ≤ K * (l * s) * h) :
    -(l * (K * (s * h) + (1 + a * (β * (s * y)) + s * D - s * V))) ≤ W := by
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hl hs.le), (abs_le.mp hb).1]

lemma contact [BookAPI] {K} (hw : Tile.Twin.{0} K)
    (o p : Cut) (b d : Bool) (z : 𝓞 E)
    {y : ℕ → ℝ} (hy : R.Height y) (t g : AbsGal F) :
    ∃ e : ℕ → ℝ, Tendsto e U.f (𝓝 0) ∧
      ∀ᶠ i in U.f, ∀ r s,
        (A.board R.T).Linked R.c (R.n i) R.sample (y i) (R.mark t i r) (R.mark g i s) →
        ∀ Q : R.S.C i,
          let B := (R.S.P i).book Q;
          -(len _ Q * e i) ≤ pairing (B (R.xCell o b t i r))
            (B ((R.yCell p d g i s).comap (A.scalar (R.n i) z))) := by
  obtain ⟨D,hD⟩ := A.gain o p (R.C * exp (R.β * R.c))
    (by have := R.C_pos; positivity) (sign b d z)
  let a := (Module.finrank ℚ E : ℝ)
  let e i := K * (speed (R.n i) * R.hiss o p i) + (1 +
    a * (R.β * (speed (R.n i) * y i)) + speed (R.n i) * D -
    speed (R.n i) * R.volume p.pre i)
  refine ⟨e, ?_, ?_⟩
  · have hu := ((R.hiss_small o p).const_mul K).add
      ((((tendsto_const_nhds (x := (1:ℝ))).add ((hy.small.const_mul R.β).const_mul a)).add
        (R.slow.mul_const D)).sub (R.cap p.pre))
    simpa only [e, volume, mul_zero, zero_mul, add_zero, sub_self] using hu
  filter_upwards [hy.window, R.large.eventually (eventually_gt_atTop 0)] with i hi hn r s hr Q
  obtain ⟨w,hx,hwet,hz⟩ := R.match_link hr
  have hy0 : 0 ≤ y i := le_trans (by unfold early; positivity) hi.1
  have hcost := hD (R.n i) _ (mul_nonneg R.β_nonneg hy0) w hwet hz
  change R.yvec _ _ _ ⬝ᵥ R.xvec _ _ _ = _ at hx
  rw [← hx] at hcost
  have hb := R.bound hw o p i b d t g r s z Q
  dsimp only at hb ⊢
  rw [book_rate, R.rate] at hb
  have he : speed (R.n i) * (log 2 * R.n i) = 1 :=
    inv_mul_cancel₀ (mul_pos log2_pos (by exact_mod_cast hn)).ne'
  exact lower (speed_pos hn) ((len _).nonneg Q) he hcost hb

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record
