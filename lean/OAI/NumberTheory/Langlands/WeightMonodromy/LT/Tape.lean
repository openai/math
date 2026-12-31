module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Congr
public import OAI.NumberTheory.Langlands.Tile.Word
public import OAI.NumberTheory.Langlands.Tile.Erase
public import OAI.NumberTheory.Langlands.Tile.Peek
import OAI.ArithmeticGeometry.Langlands.Word.Card
import OAI.NumberTheory.Langlands.RowsFrame
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Columns and rows on a word alphabet

A low column reading `erase`, assigned the negative point;
a high row reading `glance`, assigned the positive point;
in between, the full prefix `front`. Here "low"/"high" refer
to the intended layout roles, not ordering of scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands

open Word Real

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Entropy per unit depth. -/
def bps (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] : ℝ :=
  absDegree K * log (resChar K).val

theorem bps_pos : 0 < bps K := by
  exact mul_pos (by exact_mod_cast absDegree_pos K)
    (log_pos (by exact_mod_cast (resChar K).prop.one_lt))

theorem log_word (n : ℕ) : log (Nat.card (Word K n)) = n * bps K := by
  rw [Nat.card_eq_fintype_card, Word.card, Nat.cast_pow, log_pow, Nat.cast_mul, mul_assoc]
  rfl

variable (c : Codec E K) (R : Rows G K) {a b n : ℕ}

/-- Repeat with a trivial index `Unit` for the tiles API. -/
abbrev Tape (n : ℕ) := Unit → R.ι → Word K n

/-- Full alphabet entropy. -/
def width (n : ℕ) : ℝ := Fintype.card R.ι * (n * bps K)

lemma log_tape (n : ℕ) : log (Nat.card (Tape R n)) = width R n := by
  simp only [Tape, Nat.card_fun, Nat.cast_pow, log_pow, log_word, width]
  simp [Nat.card_eq_fintype_card]

def erase (hb : b ≤ n) (g : G) : Reading (Tape R n) :=
  (Tile.word c hb).erase Unit (redVec n (R.col g))

def front (hb : b ≤ n) : Reading (Tape R n) :=
  (Tile.word c hb).pre Unit R.ι

def glance (hb : b ≤ n) (h : G) : Reading (Tape R n) :=
  (Tile.word c hb).peek Unit (redVec n (R.row h))

lemma row_prim (h : G) : PrimitiveVec (redVec n (R.row h)) := R.primitive_row ..

lemma col_prim (g : G) : PrimitiveVec (redVec n (R.col g)) := R.primitive_col ..

private lemma log_unit (n : ℕ) :
    log (Nat.card (Unit → Word K n)) = n * bps K := by
  simpa [Nat.card_fun] using log_word (K := K) n

lemma erase_energy (hb : b ≤ n) (g : G) :
    (erase c R hb g).negPoint.energy = b * bps K :=
  (Tile.energy_erase _ ((col_prim R g).map _)).trans (log_unit _)

lemma glance_mass (hb : b ≤ n) (h : G) :
    (glance c R hb h).part.mass = (n-b:ℕ) * bps K :=
  (Tile.peek_mass _ _ ((row_prim R h).map _)).trans (log_unit _)

lemma front_mass (hb : b ≤ n) : (front c R hb).part.mass = width R b := by
  rw [← log_tape, Partn.mass,
    Partn.count_eq _ ((Tile.word c hb).equipBoth Unit R.ι).left.surjective]
  rfl

lemma front_mono (ha : a ≤ n) (hb : b ≤ n) (h : a ≤ b) :
    front c R ha ≤ front c R hb := by
  rw [Reading.le_def, Partn.le_def]
  intro x y e
  unfold front at *
  rw [Tile.pre_same] at *
  funext k i
  change reduce ha _ = reduce ha _
  rw [← reduce_reduce h hb, ← reduce_reduce h hb]
  exact congrArg _ (congrFun (congrFun e k) i)

lemma glance_indep (ha : a ≤ n) (hb : b ≤ n) (hab : a ≤ b) (h : G) :
    (glance c R hb h).Indep (front c R ha) :=
  (Tile.peek_indep _ _ ((row_prim R h).map _)).mono le_rfl (front_mono c R ha hb hab)

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
variable (B : Book (Tape R n) X)

lemma erase_add (ha : a ≤ n) (hb : b ≤ n) (hab : a ≤ b) (g : G) :
    ∃ r ≤ front c R hb,
    coneAdd (B (erase c R ha g).negPoint) (B (front c R hb).point) = B r.point :=
  ⟨_, Tile.through_le_pre ..,
    Tile.erase_add_deeper _ B _ (Tile.word c hab)
      (reduce_reduce hab hb) (fun _ => c.reduce_red hb _) ((col_prim R g).map _)⟩

lemma erase_pair_front (ha : a ≤ n) (hb : b ≤ n) (hab : a ≤ b) (g : G) :
    pairing (B (erase c R ha g).negPoint) (B (front c R hb).point) = -(B.rate * (a * bps K)) := by
  obtain ⟨_, le, eq⟩ := erase_add c R B ha hb hab g
  rw [B.pairing_of_add_le eq le, erase_energy]

lemma front_drop {b' : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hb' : b' ≤ n)
    (hab : a ≤ b) (hbb' : b ≤ b') (g h : G) :
    let x := B (erase c R ha g).negPoint
    let y := B (glance c R hb' h).point
    let l := B (front c R hb).point
    dist (coneAdd x l) (coneAdd y l) ^ 2 - dist x y ^ 2 = 2 * pairing x y := by
  intro x y l
  obtain ⟨r, le, eq⟩ := erase_add c R B ha hb hab g
  have i := glance_indep c R hb hb' hbb' h
  have orthog : pairing y l = 0 := B.pairing_indep i
  have post : pairing (coneAdd x l) (coneAdd y l) = pairing (coneAdd x l) l := by
    simp only [x, y, l, eq, B.add_joint i,
      B.pairing_of_le (le.trans i.le_joint_right), B.pairing_of_le le]
  rw [dist_sq_eq, post, pairing_coneAdd_right]
  rw [dist_sq_eq x y]
  simp only [← pairing_self, pairing_coneAdd_self, orthog]
  ring

omit [CAT0Cone X] in
lemma pair_back (z : BookPoint (Tape R n)) :
    pairing (B z) (B (BookPoint.const (-1))) =
      -pairing (B z) (B (BookPoint.const 1)) := by
  obtain ⟨ι, inst, p, v, rfl⟩ := z.exists_page
  rw [← p.point_const, ← p.point_const, B.pairing_point, B.pairing_point,
    ← mul_neg, ← Page.dot_neg_right]
  rfl

lemma erase_pair_back (ha : a ≤ n) (g : G) :
    pairing (B (erase c R ha g).negPoint) (B (BookPoint.const (-1))) =
      B.rate * (a * bps K) := by
  rw [pair_back, B.pairing_neg_full, neg_neg, erase_energy]

omit [CAT0Cone X] in
lemma glance_pair_back (hb : b ≤ n) (h : G) :
    pairing (B (glance c R hb h).point) (B (BookPoint.const (-1))) =
      -(B.rate * ((n-b:ℕ) * bps K)) := by
  rw [pair_back, ← Reading.point_top, B.pairing_of_le le_top, glance_mass]

variable {Ω : Type} [Finite Ω] [Nonempty Ω]

lemma read_bound (r : Reading Ω) : r.point.energy ≤ log (Nat.card Ω) := by
  rw [Reading.energy_point, ← sub_nonneg, ← r.energy_negPoint]
  exact BookPoint.energy_nonneg _

lemma neg_bound (r : Reading Ω) : r.negPoint.energy ≤ log (Nat.card Ω) := by
  rw [r.energy_negPoint]
  exact sub_le_self _ r.part.mass_nonneg

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
