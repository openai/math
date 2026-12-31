module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Driver
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Temperature
public import OAI.NumberTheory.Langlands.PadicFractionalPart

/-! # Arithmetic drive of depth-bounded sweep pads -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open Analysis.Langlands ArithmeticGeometry.Langlands

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real
open Veil

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

structure Drive (X : Input p) where
  a : Pack.Pad ℚ_[p]
  valid : a.Valid

def Input.budget (X : Input p) (r : ℝ) := ((X.q+1)*(r+2*log p) + 1) + 2*r

namespace Drive

open Block

variable {X : Input p} (d : Drive X)

instance : NeZero d.a.radix := ⟨d.valid.radix.pos.ne'⟩

def m : ℕ := ⌈d.a.depth / log p⌉₊

omit [PeriodRings] in
lemma prime_log (p : ℕ) [Fact p.Prime] : 0 < log p :=
  log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma half_size : 1/2 ≤ d.a.size := by
  have hl : (1:ℝ) ≤ d.a.layers := by exact_mod_cast d.valid.layers
  have hd : (1:ℝ) ≤ d.a.digits := by exact_mod_cast d.valid.digits
  have hg := half_g d.valid
  apply hg.trans
  exact le_mul_of_one_le_left (by linarith) (by nlinarith)

lemma depth_pos : 0 < d.a.depth := by linarith [d.valid.depth,d.half_size,d.valid.margin]

lemma m_pos : 0 < d.m := Nat.ceil_pos.mpr (div_pos d.depth_pos (prime_log p))

lemma m_le : (d.m : ℝ) ≤ d.a.depth / log p + 1 :=
  (Nat.ceil_lt_add_one (div_pos d.depth_pos (prime_log p)).le).le

abbrev B := bit p d.m
abbrev V := X.V d.m
abbrev Core := (X.Dial d.m).prod (d.B.prod (Word d.a))
abbrev Board := Label d.a d.Core

omit [PeriodRings] in
lemma log_prod (A B : Alphabet) :
    log (Nat.card (A.prod B)) = log (Nat.card A) + log (Nat.card B) := by
  change log (Nat.card (A × B)) = _
  rw [Nat.card_prod,Nat.cast_mul,log_mul] <;> exact_mod_cast Nat.card_pos.ne'

lemma budget {r : ℝ} (h : d.a.depth ≤ r*d.a.size) :
    temp d.a ^ 2 * log (Nat.card d.Board) ≤ X.budget r := by
  have hp := prime_log p
  have hm : (d.m:ℝ) * log p ≤ (r+2*log p)*d.a.size := by
    apply (mul_le_mul_of_nonneg_right d.m_le hp.le).trans
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    nlinarith [d.half_size]
  have hc : log (Nat.card d.Core) = (X.q + 1)*(d.m*log p) + d.a.size := by
    rw [Core,log_prod,X.card_dial,log_prod,B,card_bit,word_log]
    simp only [Nat.cast_pow,log_pow]
    ring
  have le : log (Nat.card d.Board) ≤ d.a.size * X.budget r := by
    apply (label_log d.valid).trans
    rw [hc,Input.budget]
    linarith [mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ X.q+1 by positivity)]
  apply (mul_le_mul_of_nonneg_left le (sq_nonneg (temp d.a))).trans
  rw [← mul_assoc,temp_scale d.valid,one_mul]

def offset (v : d.a.Word) : ℤ_[p] := ⟨d.a.shift v, by
  exact (d.valid.shift v).trans (exp_le_one_iff.mpr (neg_nonpos.mpr d.valid.margin.le))⟩

def red : ℤ_[p] →+* D p d.m := PadicInt.toZModPow d.m

def shift (v : d.a.Word) : D p d.m := d.red (d.offset v)

def up (b : D p d.m) : ℤ_[p] := b.val

lemma red_up (b : D p d.m) : d.red (d.up b) = b := by simp [up]

abbrev Test := Fin d.a.digits → ℚ_[p]

def window (t : d.Test) : Phase d.a d.B :=
  fun x j => pfrac p (t j * d.up x)

lemma window_red {t : d.Test} (h : d.a.permits t) (j) (x : ℤ_[p]) :
    d.window t (d.red x) j = pfrac p (t j * x) := by
  rw [window,← sub_eq_zero,← map_sub,pfrac_eq_zero,← mul_sub,← PadicInt.coe_sub,norm_mul]
  let y := d.up (d.red x) - x
  have ky : ‖y‖ ≤ p ^ (-(d.m:ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    change d.red (_ - _) = 0
    rw [map_sub,d.red_up,sub_self]
  apply (mul_le_mul (h j) ky (norm_nonneg _) (exp_pos _).le).trans
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,div_le_one (pow_pos hp _),
    ← le_log_iff_exp_le (pow_pos hp _), log_pow]
  apply (half_le_self d.depth_pos.le).trans
  rw [← div_le_iff₀ (prime_log p)]
  exact Nat.le_ceil _

lemma window_add {t : d.Test} (h : d.a.permits t) (j) (x y : D p d.m) :
    d.window t (x+y) j = d.window t x j + d.window t y j := by
  simpa only [window,map_add,d.red_up,PadicInt.coe_add,mul_add]
    using d.window_red h j (d.up x + d.up y)

end Drive
variable [Scope] [Clock] {X : Input p}

structure Loaded (r K : ℝ) (n : ℕ) (d : ∀ [Tick], Drive X)
    (c : ∀ [Tick], Cartridge X d.m) : Prop extends Rated K n c where
  depth_size : Often (d.a.depth ≤ r*d.a.size)
  price : Moderate rate (glim d.a.depth) ∨ Negligible base (glim d.a.g⁻¹)

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
