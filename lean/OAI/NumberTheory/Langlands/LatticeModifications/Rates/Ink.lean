module

public import OAI.NumberTheory.Langlands.LatticeModifications.Messages

/-!
# Coarse ink: the working register and message

Resolution schedule (Paper 4, deferred tests).
These depend only on global hardware, not on the donor or the
recruitment among rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Real Speed Compression

namespace Ink

/-- Relative blur. Levels 0 and 1 focus on finer arch separation;
all later levels have a common resolution. -/
def resolution (s : ℝ) : ℕ → ℝ
  | 0 => dyad (-9*s)
  | 1 => dyad (-9*s + √s)
  | _ + 2 => dyad (-5*s)

/-- Width grows strictly (sufficient to run shears toward higher levels). -/
def width (s : ℝ) (k : ℕ) : ℝ :=
  dyad (s + k * √s)

def blur (s : ℝ) (k : ℕ) : ℝ :=
  resolution s k * width s k

lemma resolution_pos (s : ℝ) (k : ℕ) : 0 < resolution s k := by
  unfold resolution
  split <;> positivity

positivity_by resolution _ _ using resolution_pos

lemma width_pos (s : ℝ) (k : ℕ) : 0 < width s k := dyad_pos _

positivity_by width _ _ using width_pos

lemma blur_pos (s : ℝ) (k : ℕ) : 0 < blur s k := by unfold blur; positivity

positivity_by blur _ _ using blur_pos

/-- The Width peel scale in physical units. -/
def reach (t : Tuner) (ι : Type) [Fintype ι] (s : ℝ) (k : ℕ) : ℝ :=
  width s k / (t.width ι).C

/-! Sample on a binary label with normalized accuracy exp(−L). -/
namespace Sample

variable (t : Tuner) (ι : Type) [Fintype ι] (L : ℝ)

def bits : ℕ := ⌈(t.width ι).C * L / log 2⌉₊

def label : Lab finiteKit :=
  .ofFinite (Fin (2 ^ bits t ι L))

lemma log_card :
    log (Nat.card (label t ι L)) = bits t ι L * log 2 := by
  change log (Nat.card (Fin _)) = _
  simp [log_pow]

lemma big :
    exp ((t.width ι).C * L) ≤ Nat.card (label t ι L) := by
  rw [← le_log_iff_exp_le (by exact_mod_cast Nat.card_pos), log_card]
  exact (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)

lemma size (hL : 1 ≤ L) :
    log (Nat.card (label t ι L)) ≤ (t.width ι).C * L + log 2 := by
  rw [log_card]
  have h0 : 0 ≤ L := zero_le_one.trans hL
  have := (t.width ι).C_pos
  rw [← sub_le_iff_le_add, ← sub_one_mul]
  exact (le_div_iff₀ (log_pos (by norm_num))).mp <|
    sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le

def vector : label t ι L → V ι :=
  Classical.epsilon fun v =>
    (t.width ι).Fine v (exp (-L)) ∧ ∀ i, ‖v i‖ ≤ (t.width ι).C * L^2

lemma spec (hL : 1 ≤ L) :
    (t.width ι).Fine (vector t ι L) (exp (-L)) ∧
    ∀ i, ‖vector t ι L i‖ ≤ (t.width ι).C * L^2 :=
  Classical.epsilon_spec ((t.width ι).exists_sample _ _ hL (big ..))

def msg (w b : ℝ) : Msg ι Unit (label t ι L) where
  σ _ := b
  m i := (w • vector t ι L i, ())
  smooth := none

lemma valid (w b : ℝ) (hb : 0 < b) :
    (msg t ι L w b).Valid :=
  ⟨fun _ => hb, fun _ h => by cases h⟩

lemma fine (w b : ℝ) (hw : 0 < w) (hL : 1 ≤ L) :
    (t.width ι).Fine (fun i => w⁻¹ • ((msg t ι L w b).m i).1) (exp (-L)) := by
  simpa only [msg, inv_smul_smul₀ hw.ne'] using (spec t ι L hL).1

end Sample

variable (t : Tuner) (ι : Type) [Fintype ι] (s : ℝ)

abbrev label := Sample.label t ι (100*s)

/-- Working row message at level k. -/
def msg (k : ℕ) : Msg ι Unit (label t ι s) :=
  Sample.msg t ι (100*s) (width s k) (blur s k)

lemma valid (k : ℕ) : (msg t ι s k).Valid :=
  Sample.valid _ _ _ _ _ (blur_pos ..)

end Ink

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
