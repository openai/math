module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Deep
public import OAI.ArithmeticGeometry.Langlands.Pack.Pad
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower

/-!
# Deep sweep: placement in height

Take synthesis horizon H = √g, where g is log radix.
This is much greater than exp T. All depths are affordable
relative to the stage horizon.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
open scoped _root_.OAI.Analysis.Langlands
open Logic.Langlands.Pulse Real ArithmeticGeometry.Langlands.Pack

def temp (a : Pad ℝ) : ℝ := 1/√(a.size)
def rise (a : Pad ℝ) : ℝ := √(a.g)
def count (a : Pad ℝ) := a.layers * a.digits

lemma log_word (a : Pad ℝ) : log (Nat.card a.Word) = a.size := by
  simp [Pad.Word,Pad.Row,Pad.size,Pad.g,log_pow]
  ring

lemma size (a : Pad ℝ) : a.size = count a * a.g := by
  simp [count,Pad.size]

section
variable {a : Pad ℝ} (h : a.Valid)
include h

lemma digit_pos : 0 < a.g := log_pos (by exact_mod_cast h.radix.one_lt)

lemma many : 0 < count a := Nat.mul_pos h.layers h.digits

lemma digit_le : a.g ≤ a.size := by
  rw [size]
  exact le_mul_of_one_le_left (digit_pos h).le (by exact_mod_cast many h)

lemma size_pos : 0 < a.size := (digit_pos h).trans_le (digit_le h)

lemma size_le : a.size ≤ a.depth := by linarith [h.depth,h.margin,size_pos h]

lemma depth_pos : 0 < a.depth := (size_pos h).trans_le (size_le h)

lemma fee (x : ℝ) : temp a^2 * x = x / a.size := by
  rw [temp,one_div,inv_pow,sq_sqrt (size_pos h).le,inv_mul_eq_div]

end

variable [Scope]

structure Chart (T : ∀ [Tick], ℝ) (a : ∀ [Tick], Pad ℝ) : Prop where
  deep : Deep uf (fun i => @T ⟨i⟩) (fun i => @a ⟨i⟩)

namespace Chart

open Analysis.Langlands

variable {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ}
  (c : Chart T a)
include c

lemma valid : Often a.Valid := c.deep.valid
lemma big : Huge (glim T) := c.deep.big
lemma expBig : Huge (glim T).exp := huge_ex c.big

lemma square : glim (rise a)^2 = glim a.g := by
  pulse [c.valid] with v; exact sq_sqrt (digit_pos v).le

lemma digit : Moderate (glim (rise a)) (glim a.g) := by
  rw [← c.square]; exact moderate_self.pow _

lemma scale : PowerGap (glim T).exp (glim (rise a)) :=
  c.deep.scale.mono_right c.digit

lemma depth : Moderate (glim (rise a)) (glim a.depth) :=
  c.digit.trans c.deep.quiet

lemma growth : (glim T).exp ≺ₙ glim (rise a) :=
  not_leO.mp (fun g => c.scale.not_moderate g.moderate)

lemma tall : Huge (glim (rise a)) :=
  ⟨by pulse [c.valid] with v; exact sqrt_pos.mpr (digit_pos v),
   c.expBig.2.trans c.growth⟩

lemma plenty : glim T ≺ₙ glim (rise a) :=
  (leO_of_le c.big.pos.le (le_ex _)).trans_lt c.growth

lemma save : Negligible (glim T).exp (glim (rise a))⁻¹ :=
  (negligible_inv c.tall.pos.ne').mpr c.scale.not_moderate

lemma tiny : glim (rise a) ≺ₙ glim a.g := by
  rw [← c.square,sq]
  simpa using (mul_ltO_mul_right c.tall.pos.ne').mpr c.tall.2

lemma lower : glim (rise a) ≺ₙ glim a.depth :=
  c.tiny.trans_le (leO_of_abs_le (by
    pulse [c.valid] with v; rw [abs_of_pos (digit_pos v),abs_of_pos (depth_pos v)]
    exact (digit_le v).trans (size_le v)))

lemma upper : glim a.depth ≺ₙ (glim (rise a)).exp :=
  not_leO.mp (fun g => (gap_ex c.tall).not_moderate (c.depth.trans g.moderate))

lemma charge : Negligible (glim T).exp
    (glim (temp a^2 * count a * rise a)) := by
  convert c.save using 1
  pulse [c.valid] with v
  have n := many v
  rw [fee v,size,← sq_sqrt (digit_pos v).le,rise]
  have := digit_pos v; field_simp

lemma horizonErr : Negligible (glim T).exp (glim (temp a^2 * rise a)) := by
  refine c.charge.mono (leO_of_abs_le ?_)
  pulse [c.valid] with v
  have : 0 < rise a := sqrt_pos.mpr (digit_pos v)
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast many v)) this.le

end Chart
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
