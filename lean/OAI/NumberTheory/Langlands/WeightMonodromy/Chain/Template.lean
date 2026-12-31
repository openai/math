module

public import OAI.Analysis.Langlands.Square.Measure

/-!
# Chain sectors

Paper 7, `tests-chain`, K0. We fix templates and constants once for
all node lengths up to X. Width, drive shift and ratio depend only
on X. The central *weights* are α+j after j multiplications: divide
this by α+m to get the intended share of total radius.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open Analysis.Langlands.Square MeasureTheory

structure Template (X : ℝ) where
  face : Face
  θ : ℝ

/-- Chain ratio. -/
def ratio (X : ℝ) : ℝ := X⁻¹ ^ 1200

/-- Drive shift. -/
def gap (X : ℝ) : ℝ := X⁻¹ ^ 2400

/-- Half-width. -/
def rad (X : ℝ) : ℝ := X⁻¹ ^ 3200

variable {X : ℝ}

lemma ratio_pos (hX : 0 < X) : 0 < ratio X :=
  pow_pos (inv_pos.mpr hX) _

lemma gap_pos (hX : 0 < X) : 0 < gap X :=
  pow_pos (inv_pos.mpr hX) _

lemma rad_pos (hX : 0 < X) : 0 < rad X :=
  pow_pos (inv_pos.mpr hX) _

def weight (X : ℝ) (j : ℕ) : ℝ := j + ratio X

lemma weight_zero : weight X 0 = ratio X :=
  (congrArg (· + ratio X) Nat.cast_zero).trans (zero_add _)

lemma weight_pos (hX : 0 < X) (j : ℕ) : 0 < weight X j :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (ratio_pos hX)

def breadth (X : ℝ) (m j : ℕ) : ℝ :=
  if j = 0 ∨ j = m then rad X else 2 * rad X

namespace Template

variable (t : Template X)

def zone (c w : ℝ) : Set Angle :=
  {t.face} ×ˢ Set.Icc (c-w) (c+w)

lemma mem_zone {a : Angle} {c w : ℝ} :
    a ∈ t.zone c w ↔ a.1 = t.face ∧ |a.2 - c| ≤ w :=
  and_congr Iff.rfl (by
    rw [abs_le, Set.mem_Icc]; constructor <;>
      rintro ⟨_, _⟩ <;> constructor <;> linarith)

lemma compact_zone (c w : ℝ) : IsCompact (t.zone c w) :=
  isCompact_singleton.prod isCompact_Icc

lemma measurable_zone (c w : ℝ) : MeasurableSet (t.zone c w) :=
  (t.compact_zone c w).measurableSet

def home : Set Angle := t.zone t.θ (rad X)

def drive : Set Angle := t.zone (t.θ - gap X) (rad X)

def center (m j : ℕ) : ℝ := t.θ + ((m : ℝ)-j) / weight X j * gap X

def strip (m j : ℕ) : Set Angle := t.zone (t.center m j) (breadth X m j)

/-- Anchor sector. -/
def anchor (m : ℕ) : Set Angle := t.strip m 0

lemma strip_last (m : ℕ) : t.strip m m = t.home := by
  simp [strip, center, breadth, home]

def coord (a : Angle) : ℝ := (a.2 - t.θ) / gap X

lemma measurable_home : MeasurableSet t.home := t.measurable_zone _ _
lemma measurable_drive : MeasurableSet t.drive := t.measurable_zone _ _
lemma measurable_strip (m j : ℕ) : MeasurableSet (t.strip m j) := t.measurable_zone _ _
lemma measurable_anchor (m : ℕ) : MeasurableSet (t.anchor m) := t.measurable_strip _ _

/-- Small drift per step (in log-radius). -/
def drift (X : ℝ) : ℝ := X⁻¹ ^ 500

lemma drift_pos (hX : 0 < X) : 0 < drift X :=
  pow_pos (inv_pos.mpr hX) _

/-- Constraints on templates for the field-chain theorem. -/
structure Good : Prop where
  large : 1000 ≤ X
  inside : |t.θ| ≤ 1 - drift X
  home : t.home ⊆ arcOpen
  drive : t.drive ⊆ arcOpen
  strip {m j : ℕ} (hm : (m : ℝ) ≤ X) (hj : j ≤ m) : t.strip m j ⊆ arcOpen
  coord_home {a} (ha : a ∈ t.home) : |t.coord a| ≤ drift X
  coord_drive {a} (ha : a ∈ t.drive) : |t.coord a + 1| ≤ drift X
  coord_anchor {m : ℕ} {a} (ha : a ∈ t.anchor m) :
    |t.coord a - m / ratio X| ≤ drift X
  mass_pos : 0 < ω.real t.home
  mass_drive : |ω.real t.drive - ω.real t.home| ≤ drift X * ω.real t.home
  mass_anchor {m : ℕ} (hm : (m : ℝ) ≤ X) :
    |ω.real (t.anchor m) - ω.real t.home| ≤ drift X * ω.real t.home
  lt_drive {m j : ℕ} (hm : (m : ℝ) ≤ X) (hj : j ≤ m)
    {b c} (hb : b ∈ t.drive) (hc : c ∈ t.strip m j) : b.2 < c.2
  lt_step {m j : ℕ} (hm : (m : ℝ) ≤ X) (hj : j < m)
    {a c} (ha : a ∈ t.strip m j) (hc : c ∈ t.strip m (j+1)) : c.2 < a.2

  shares {m j : ℕ} (hm : (m : ℝ) ≤ X) (hj : j < m)
    {a b c} (ha : a ∈ t.strip m j) (hb : b ∈ t.drive) (hc : c ∈ t.strip m (j+1))
    {r u v : ℝ} (hr : u + v = r) (he : u * a.2 + v * b.2 = r * c.2) :
    ∃ e f, |e| ≤ drift X ∧ |f| ≤ drift X ∧
      u = r * Real.exp e * weight X j / weight X (j + 1) ∧
      v = r * Real.exp f / weight X (j + 1)

end Template

/-- One common packing, allowing mixed length. -/
structure Pack (X : ℝ) where
  n : ℕ
  get : Fin n → Template X
  good : ∀ i, (get i).Good
  bound : (n : ℝ) ≤ X ^ 5000
  home : Pairwise (fun i j => Disjoint (get i).home (get j).home)
  drive : Pairwise (fun i j => Disjoint (get i).drive (get j).drive)
  mass_home :
    (∑ i, ω.real (get i).home) ∈ Set.Icc (1 - X⁻¹ ^ 100) 1
  mass_drive :
    (∑ i, ω.real (get i).drive) ∈ Set.Icc (1 - X⁻¹ ^ 100) 1

class PackingAPI : Prop where
  pack {X : ℝ} (hX : 1000 ≤ X) : Nonempty (Pack X)

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
