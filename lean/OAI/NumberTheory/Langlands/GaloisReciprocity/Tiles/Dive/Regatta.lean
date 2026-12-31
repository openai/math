module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Plank
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Gear
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stage.DeepRefinement
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower

/-!
# Deep dive budgets and spool offers

At horizon √g, with pad digit cost g and pad-dependent
temperature. At deep synthesis:

* Encoded entire word with cost comparable to digit count × g.
* One row reading with the same or fewer digits, cost g each.

So the synthesis charges fit, independently of number of digits.
We use the raw kit for the former (`Wet`), full kit for the latter
(`Bright`, no dither).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
open ArithmeticGeometry.Langlands.Pack Logic.Langlands.Pulse Real

variable {M : Mission}

section
variable (L : Stage M) (a : Pad ℝ) [NeZero a.radix] (n : ℕ) [NeZero n]
  (K : ℕ) (q : Alphabet)

def Wet : Prop :=
  ∀ b, Stage.FitsBand (rise a) b → ∀ R ∈ Set.Icc 1 (exp (rise a)),
    L.Synth .low b K (rise a) R (drum a) (count a) q
      (fun i => Stage.hide (words a) n (L.dir .low b M.d i) a.shift)

def Bright : Prop :=
  ∀ θ, a.permits θ → ∀ b, Stage.FitsBand (rise a) b → ∀ R ∈ Set.Icc 1 (exp (rise a)),
    L.Synth .high b K (rise a) R a.radix a.digits q
      (fun i => Stage.bare n a.radix (L.dir .high b M.d i) θ)

lemma Gear.full {a : Pad ℝ} {K n} (g : Gear K a n) :
    Stage.FullRange K (rise a) n a.radix a.digits where
  ylarge := g.deep.ylarge
  ymax := g.roof
  large := g.ratio
  nonempty := g.digits
  max := g.row_size.trans ((size_le g.toValid).trans (g.grid.trans g.roof))

end

variable [Scope] [Clock]

structure Race (T : ∀ [Tick], ℝ) (a : ∀ [Tick], Pad ℝ)
    (L : ∀ [Tick], Stage M) (n : ∀ [Tick], ℕ) : Prop
    extends Lodge T a L (exp (3*rise a)) n where
  chart : Chart T a
  kit : ∃ K, Often (L.DeepKit K (rise a))

namespace Race

open Analysis.Langlands

variable {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ}
    {L : ∀ [Tick], Stage M} {n : ∀ [Tick], ℕ}
    (r : Race T a L n)
include r

lemma gear (K) : Often (Gear K a n) := r.chart.gear K r.grid

section
variable [∀ [Tick], NeZero a.radix] [∀ [Tick], NeZero n]

lemma wet : ∃ (K : ℕ) (q : ∀ [Tick], Alphabet), Often (Wet L a n K q) := by
  have : Nonempty Alphabet := ⟨.ofFinite Unit⟩
  obtain ⟨K,f⟩ := r.kit
  refine ⟨K,Often.choose ?_⟩
  pulse [f,r.gear K] with k g
  exact k.negative _ _ _ g.deep _ _ g.negative

lemma bright [Anchor] : ∃ (K : ℕ) (q : ∀ [Tick], Alphabet), Often (Bright L a n K q) := by
  have : Nonempty Alphabet := ⟨.ofFinite Unit⟩
  obtain ⟨J,f⟩ := r.kit
  obtain ⟨K,_,t⟩ := Stage.refine_deep M J
  refine ⟨K,Often.choose ?_⟩
  pulse [r.world.valid,limited_one.lt r.chart.tall,f,r.gear K] with v p f g
  obtain ⟨q,w⟩ := (t L v _ p.le f).positive _ _ _ g.full
  exact ⟨q,fun θ hp => w θ (g.scale hp)⟩

end

lemma reserve : PowerGap rate (glim (rise a)).exp :=
  credit.trans (r.limit.trans (r.chart.scale.trans (gap_ex r.chart.tall)))

lemma pay : rate ≤ (glim (rise a)).exp :=
  (r.reserve.ltO.lt (ex_pos _).le).le

lemma fits {b : ∀ [Tick], Band} (h : Docked (2*T) b) :
    Often (Stage.FitsBand (rise a) b) :=
  (h.mono (((limited_std 2).mul_ltO r.chart.plenty).lt r.chart.tall.pos.le).le).fits r.reserve

omit [Clock] r in
lemma up : Often (0 ≤ rise a) := by pulse; exact sqrt_nonneg _
omit [Clock] r in
lemma heat : Often (0 ≤ temp a) := by pulse; unfold temp; positivity
lemma count_pos : Often (0 < count a) := by pulse [r.valid]; exact many
lemma radix_log : Often (0 < log a.radix) := by pulse [r.valid]; exact digit_pos

lemma drum_log : Often (0 < log (drum a)) := by
  pulse [r.gear 0] with g
  exact (mul_pos (by norm_num) (digit_pos g.toValid)).trans_le g.rhythm.1

lemma toll : Moderate base (glim (temp a^2 * (count a * log (drum a)))) := by
  refine (limited_std 3).moderate.of_le ?_ ?_
  · pulse [r.drum_log] with p; positivity
  · pulse [r.gear 0] with g
    rw [fee g.toValid,div_le_iff₀ (size_pos g.toValid)]
    exact g.capacity.2

lemma count_charge : Negligible base (glim (temp a^2 * count a * rise a)) :=
  (between.trans (credit.trans r.limit)).moderate.of_negligible r.chart.charge

lemma digit_charge : Negligible base (glim (temp a^2 * a.digits * rise a)) := by
  refine r.count_charge.mono (leO_of_le ?_ ?_)
  · pulse; have : 0 ≤ rise a := sqrt_nonneg _; positivity
  · pulse [r.valid] with v
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
      exact_mod_cast Nat.le_mul_of_pos_left _ v.layers)
      (sq_nonneg _)) (sqrt_nonneg _)

lemma jitter : ink (temp a^2 * (4 * a.digits)) = 0 := by
  refine ink_eq_zero.mpr (r.digit_charge.mono (leO_of_le (by pulse; positivity) ?_))
  pulse [(limited_std 4).lt r.chart.tall] with p
  rw [mul_comm 4,← mul_assoc]
  gcongr

end Race
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
