module

public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule

/-!
# Reserving and inserting workers

Mark which leaf registers are present on a chip. This permits removing a
set of workers ("reserve"), and also appending extra badges with scanner
absent ("workers only"). The experiment depends *only* on the actual
finite set of leaf indices. We give ourselves an infinite binary sequence
to select worker pairs consistently across microscopes; arbitrary
fractions of the stock are possible since they are weighted geometrically.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

abbrev WorkerSet := ℕ → Bool

@[ext]
structure TrimBits where
  scan : Bool
  work : WorkerSet

namespace TrimBits

variable (t : TrimBits) (m : Micro)

def has : m.Leaf → Bool
  | none => t.scan
  | some w => t.work w.1

def leaves : Finset m.Leaf := Finset.univ.filter (t.has m ·)

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma scanner : none ∈ t.leaves m ↔ t.scan = true := by
  simp [leaves, has]
set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma worker (w : m.Worker) : some w ∈ t.leaves m ↔ t.work w.1 = true := by
  simp [leaves, has]

def rank : ℝ := m.tail ^ (t.leaves m).card

lemma rank_pos : 0 < t.rank m := by unfold rank; positivity
positivity_by rank _ _ using rank_pos

end TrimBits
namespace WorkerSet
variable (w : WorkerSet) (m : Micro)

/-- Fraction of nominal width supplied (by retained workers of both kinds),
in the limit. -/
def width : ℝ :=
  ∑' k : ℕ, if w k then (2 ^ (k+1))⁻¹ else 0

def widthAt : ℝ := ∑ l : m.Worker, if w l.1 then m.frac l else 0

end WorkerSet

namespace TrimBits
variable (m : Micro)

instance : Top TrimBits := ⟨⟨true, fun _ => true⟩⟩

@[simp] lemma top_scan : (⊤ : TrimBits).scan = true := rfl
@[simp] lemma top_work (k) : (⊤ : TrimBits).work k = true := rfl
@[simp] lemma top_leaves : (⊤ : TrimBits).leaves m = Finset.univ := by
  ext (_|w) <;> simp
@[simp] lemma top_rank : (⊤ : TrimBits).rank m = m.mass := by
  simp [rank,Micro.mass]

def cost (t : TrimBits) (q : Gears) (x : Chip) (m : Micro) : ℝ :=
  t.rank m * (if t.scan then q.density x m * q.mu x m else 1)

@[simp] lemma top_cost (q : Gears) (x : Chip) :
    (⊤ : TrimBits).cost q x m = q.cost x m := by simp [cost,Gears.cost,mul_assoc]

lemma cost_pos (t : TrimBits) (q : Gears) (x : Chip) (m : Micro) : 0 < t.cost q x m := by
  unfold cost
  split <;> positivity
positivity_by cost _ _ _ _ using cost_pos

end TrimBits

abbrev Reserve := Badge → WorkerSet

namespace Reserve

variable (P : Reserve) (A : Badges)

abbrev bits (b : Badge) : TrimBits := ⟨true, P b⟩

@[simp]
lemma top_bits (b : Badge) : (⊤ : Reserve).bits b = ⊤ := rfl

def mass (m : Badge → Micro) : ℝ :=
  ∏ b ∈ A, (P.bits b).rank (m b)

lemma mass_pos (m : Badge → Micro) : 0 < P.mass A m :=
  Finset.prod_pos fun _ _ => TrimBits.rank_pos ..
positivity_by mass _ _ _ using mass_pos

@[simp] lemma top_mass (m : Badge → Micro) : (⊤ : Reserve).mass A m = A.mass m := by
  simp [mass,Badges.mass]

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

def unit (q : Gears) (s : Schedule c) (x : Badge → Chip) (m : Badge → Micro) : ℝ :=
  (A.unit q s x m / A.mass m) * P.mass A m

lemma unit_pos (q : Gears) (s : Schedule c) (x : Badge → Chip) (m : Badge → Micro) :
    0 < P.unit A q s x m := by unfold unit; positivity
positivity_by unit _ _ _ _ _ _ using unit_pos

@[simp] lemma top_unit (q : Gears) (s : Schedule c) (x : Badge → Chip) (m : Badge → Micro) :
    (⊤ : Reserve).unit A q s x m = A.unit q s x m := by
  rw [unit, top_mass, div_mul_cancel₀ _ (Badges.mass_pos ..).ne']

end Reserve

end OAI.NumberTheory.Langlands.LatticeModifications
