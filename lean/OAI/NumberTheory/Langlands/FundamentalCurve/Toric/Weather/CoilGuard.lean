module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Weather
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PingRate
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink.InkMove
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Azimuth.CarryFuzz
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Coil stability and proximity to a full stamp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}

namespace Weather
open Real

variable {i : Ink T} {m k : ℕ} {l : Pen}
variable (h : Weather i m l)
include h

lemma reserve : volumeRate i.w (Loop m) = 1/100 := by
  rw [volumeRate,Loop.card,Nat.cast_pow,Nat.cast_ofNat,h.rate,pingRate_full h.big]

lemma bit_free : 2 * √(volumeRate i.w Bool) ≤ 0.000001 := by
  simp [volumeRate,h.rate]
  growth unfold [bigDial] [h.big,pingRate_le h.big]

lemma tail_free : 2 * √(volumeRate i.w (Fin (2^(m-musicBits m)))) ≤ 0.000001 := by
  have tail : (m - musicBits m)*10^16 ≤ m := by
    rw [musicBits,Nat.sub_sub_self (Nat.div_le_self ..)]
    exact Nat.div_mul_le_self ..
  rw [volumeRate,Nat.card_fin,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,h.rate]
  growth unfold [bigDial] [h.big,pingRate_le h.big,tail]

variable [i.Good]

lemma err_small [Finite A] [Nonempty A] [Finite B] [Nonempty B] (p : Leaf T A X)
    (f : A → B) (hc : Nat.card B ≤ 2^m) :
    i.err p f (i.scan p f l) ≤ 0.000002 := by
  have hv : volumeRate i.w B ≤ (1:ℝ)/100 := by
    rw [← h.reserve,volumeRate,volumeRate,Loop.card]
    apply mul_le_mul_of_nonneg_left _ i.pos.le
    exact log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast hc)
  refine (i.err_scan p f l (a := 100) (by norm_num) (by rw [h.cap]; linarith)).trans ?_
  rw [h.cap]
  grw [h.mesh]
  growth

omit h [Compatible R] [i.Good] in
private lemma bin_size (m : ℕ) : Nat.card (Fin (2^musicBits m)) ≤ 2^m := by
  rw [Nat.card_fin]
  exact Nat.pow_le_pow_right (by decide) (musicBits_le m)

lemma raw (u : Inlet H k) (hm : m ≤ k) (j) :
    (drumLoop T k).Stopped i ((u.coil m l).sound i k j) 0.0001 := by
  rw [u.sound_end l i j hm]
  intro A B _ _ _ _ X q g hg t Q
  have hb := (musicBits_le m).trans hm
  let p := u.orient j
  let f := p.bin (musicBits m)
  let F := i.scan (stampLoop T k) f l
  let e := (drumLoop T k).keying (fun a => t (g a))
  refine (i.move (q ⊗ₚ stampLoop T k) (hg.prod (p.fair_bin hb)) (Q ⊗ₛ F) e.symm).trans ?_
  grw [i.err_tensor _ _ _ _ hg (p.fair_bin hb),
    show i.err (stampLoop T k) f F ≤ _ from h.err_small _ _ (bin_size m)]
  have he : fuzz i.w (Prod.map g f) (fun a => (Prod.map g f) (e.symm a)) ≤ 0.000001 :=
    (p.carry_fuzz hb i.pos.le g (fun b => (t b)⁻¹)).trans h.bit_free
  grw [he]
  linarith

lemma near_full (u : Inlet H k) (hm : m ≤ k) (j) :
    ((u.coil m l).sound i m j).d (i.scan (stampLoop T m) (fun x => x) l) ≤ 0.00001 := by
  rw [u.sound_eq l i j le_rfl hm]
  let p := (u.orient j).sub hm
  have hb := musicBits_le m
  refine (i.d_le_err (stampLoop T m) _ _ (p.fair_bin hb) Fair.id).trans ?_
  grw [p.bin_fuzz hb i.pos.le, h.tail_free, h.err_small _ _ (bin_size m),
    h.err_small _ _ (Loop.card m).le]
  norm_num

lemma loud :
    0.099 ≤ (i.scan (stampLoop T m) (fun x => x) l).d 0 := by
  have e := (i.norm_err (stampLoop T m) Fair.id _).trans
    (h.err_small _ _ (Loop.card m).le)
  have s : √(volumeRate i.w (Loop m)) = 0.1 := by
    rw [h.reserve, sqrt_eq_iff_eq_sq] <;> norm_num
  rw [s] at e
  linarith [(abs_le.mp e).1]

end Weather
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
