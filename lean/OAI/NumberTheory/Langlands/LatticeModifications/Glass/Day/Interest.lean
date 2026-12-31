module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Day.Matins

/-!
# Interest and cell factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Day

set_option autoImplicit false

open scoped Classical
open Chorale Filter
open scoped _root_.Topology

variable {Z : Finset ℕ} {ι : Type} [Fintype ι]

open Crystal.Singer
variable (d : Day Z ι)

lemma levy_pos (n : ℕ) {g} (hg : 0 < g) : 0 < levy n g := by
  unfold levy; positivity

def reference := d.left.ratio d.Q.G

lemma ref_pos : 0 < d.reference := d.left.ratio_pos d.Q.g_pos

namespace Turn

variable {d} (t : d.Turn)

def cell := t.packet.a ^ Fintype.card ι / (Fintype.card ι).factorial

lemma cell_pos : 0 < t.cell := by
  have := t.packet.pos
  unfold cell
  positivity

lemma pow_ratio (g : ℝ) :
    t.ratio g ^ Fintype.card ι =
      (d.α * d.z⁻¹) ^ Fintype.card ι * (t.cell * levy (Fintype.card ι) g) := by
  have h : ((Fintype.card ι).factorial : ℝ) ≠ 0 := by positivity
  unfold cell levy
  rw [← mul_div_assoc _ _ (g ^ Fintype.card ι), div_mul_cancel₀ _ h]
  simp only [ratio, mul_pow, div_pow]
  ring

end Turn

def girth := d.left.cell * levy (Fintype.card ι) d.Q.G

lemma girth_pos : 0 < d.girth := mul_pos d.left.cell_pos (levy_pos _ d.Q.g_pos)

def interest := d.girth ^ Fintype.card Z

lemma interest_pos : 0 < d.interest := pow_pos d.girth_pos _

lemma interest_eq :
    d.interest = d.fast.size * d.Q.mult (Fintype.card ι) := by
  unfold interest girth
  rw [mul_pow]; rfl

/-- Area adjustment to total mass. -/
def adjust :=
  d.toFestival.multiplier / d.z ^ Fintype.card (Z × ι)

lemma ref_v_interest :
    (d.reference^Fintype.card ι)^Fintype.card Z / d.interest = d.adjust := by
  rw [reference, Turn.pow_ratio, mul_pow, ← pow_mul]
  change (_ * d.girth ^ Fintype.card Z) / _ = _
  rw [interest, mul_div_cancel_right₀ _ (pow_pos d.girth_pos _).ne']
  rw [mul_pow, Nat.mul_comm, ← Fintype.card_prod, inv_pow, ← div_eq_mul_inv]
  rfl

namespace Turn

variable {d} (t : d.Turn)

def fraction := t.cell/d.girth
lemma frac_pos : 0 < t.fraction := div_pos t.cell_pos d.girth_pos

lemma tilt (g : ℝ) :
    t.ratio g ^ Fintype.card ι =
      d.reference ^ Fintype.card ι * (t.fraction * levy (Fintype.card ι) g) := by
  rw [reference, pow_ratio, pow_ratio]
  change _ = (_ * d.girth) * _
  rw [fraction, mul_assoc _ d.girth, ← mul_assoc d.girth, mul_div_cancel₀ _ d.girth_pos.ne']

lemma fraction_pow :
    t.fraction ^ Fintype.card Z = t.packet.size / d.interest := by
  rw [fraction, div_pow, interest]
  rfl

end Turn

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Day
