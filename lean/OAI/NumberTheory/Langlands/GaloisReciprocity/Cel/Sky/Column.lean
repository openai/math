module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Geometry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Carousel

/-! Column scripts realized in profiles. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet Elementary

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {e A : Amp} {I : Finset ℤ}

lemma Grid.unique {g : Grid e I} {x : ℝ} {a b} {i j} (hi : x ∈ (g.arc a i).set)
    (hj : x ∈ (g.arc b j).set) : a = b ∧ i = j := by
  have hx := g.inside a i hi
  have hij : i = j := Subtype.ext (band_unique hx (g.inside b j hj))
  subst j
  exact ⟨(g.partition i x hx).unique hi hj, rfl⟩

lemma Grid.in_box {g : Grid e I} {x : ℝ} {a i} (hi : x ∈ (g.arc a i).set) :
    x ∈ box e I :=
  band_box i.property (g.inside _ _ hi)

lemma Grid.coverage (g : Grid e I) {x} (hx : x ∈ box e I) :
    ∃ a i, x ∈ (g.arc a i).set := by
  obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨a, ha, -⟩ := g.partition ⟨i, hi⟩ x h
  exact ⟨_, _, ha⟩

variable (g : Grid e I) (F : Palette l)

def column (a : g.Col) (x : Script A I F.Part) : Profile K :=
  ∑ i, ∑ b, strip (g.arc a i) (F.patch b) (age (x i b))

variable {g F} {a : g.Col} (x y : Script A I F.Part) {z : TimeGroup K}

lemma column_eval {i b} (hi : z.1.toAdd ∈ (g.arc a i).set)
    (hb : l.mark z.2 ∈ F.cell b) :
    column g F a x z = (x i b).val := by
  simp only [column, Profile.sum_apply, strip, Profile.coe_strip, Set.indicator,
    rect, Set.mem_prod, Set.mem_preimage, F.pull]
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single b, ite_eq_left ⟨hi,hb⟩]
  · rfl
  · exact fun c hc => ite_eq_right fun h => hc ((F.partition _).unique h.2 hb)
  · exact fun j hj => Finset.sum_eq_zero fun _ _ =>
      ite_eq_right fun h => hj (Grid.unique h.1 hi).2

set_option backward.isDefEq.respectTransparency.types false in
lemma column_zero (h : ¬ ∃ i, z.1.toAdd ∈ (g.arc a i).set) :
    column g F a x z = 0 := by
  push Not at h
  simp [column, strip, Set.indicator, rect, h]

lemma column_inf :
    column g F a (x ⊓ y) = column g F a x ⊓ column g F a y := by
  ext z
  rw [Profile.inf_apply]
  by_cases h : ∃ i, z.1.toAdd ∈ (g.arc a i).set
  · obtain ⟨i, hi⟩ := h
    obtain ⟨b, hb⟩ := (F.partition (l.mark z.2)).exists
    rw [column_eval _ hi hb, column_eval _ hi hb, column_eval _ hi hb]
    rfl
  · rw [column_zero _ h, column_zero _ h, column_zero _ h, inf_idem]

lemma column_mono : Monotone (column (A := A) g F a) := by
  intro x y h
  rw [← inf_eq_left, ← column_inf, inf_eq_left.mpr h]

lemma column_dot (i b) (h : Level A) :
    column g F a (dot i b h) = strip (g.arc a i) (F.patch b) (age h) := by
  have z (j c) (hn : ¬(j = i ∧ c = b)) :
      strip (g.arc a j) (F.patch c) (age (dot i b h j c)) = 0 := by
    ext x
    erw [dot, ite_eq_right hn, Profile.zero_apply, strip, Profile.coe_strip]
    unfold Set.indicator
    split <;> rfl
  rw [column, Fintype.sum_eq_single i, Fintype.sum_eq_single b, dot,
    ite_eq_left ⟨rfl, rfl⟩]
  · exact fun c hc => z _ _ fun hh => hc hh.2
  · exact fun j hj => Finset.sum_eq_zero fun _ _ => z _ _ fun hh => hj hh.1

lemma column_white (u : I → Level A) :
    column g F a (white u) = (blank g a u).pull 1 := by
  ext z
  simp only [column, blank, white, Profile.pull_apply, Profile.sum_apply, strip,
    Profile.coe_strip, Set.indicator, rect, Set.mem_prod, Set.mem_preimage, F.pull]
  obtain ⟨b, hb⟩ := (F.partition (l.mark z.2)).exists
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single b]
  · have : ∀ z, z ∈ (⊤ : Patch Unit).set := fun _ => trivial
    simp [hb, this]
  · exact fun c hc => ite_eq_right fun h => hc ((F.partition _).unique h.2 hb)

set_option backward.isDefEq.respectTransparency.types false in
lemma Calibration.mass {long} (r : Calibration A F g long) :
    (column g F a x).mass = (r.r a).mass x := by
  simp only [column, Profile.mass_sum, strip, Profile.mass_strip, rect, kappa,
    Measure.real, Measure.prod_prod, Rig.mass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  rw [ENNReal.toReal_mul, r.width, ← g.length a i, r.weights, ← mul_assoc]
  rfl

variable (g F)

/-- Across columns. -/
def wall (s : Finset g.Col) (X : g.Col → Script A I F.Part) : Profile K :=
  ∑ a ∈ s, column g F a (X a)

variable {g F} (X : g.Col → Script A I F.Part) {s : Finset g.Col}

@[simp] lemma wall_empty : wall g F ∅ X = 0 := by simp [wall]

@[simp] lemma wall_singleton : wall g F {a} X = column g F a (X a) := by simp [wall]

lemma wall_eval {i b} (hi : z.1.toAdd ∈ (g.arc a i).set) (hb : l.mark z.2 ∈ F.cell b) :
    wall g F s X z = if a ∈ s then (X a i b).val else 0 := by
  rw [wall, Profile.sum_apply]
  have h : ∀ c ∈ s, column g F c (X c) z = if a = c then (X a i b).val else 0 := by
    intro c _
    split
    · subst c; exact column_eval _ hi hb
    · rename_i hn
      exact column_zero _ fun ⟨_, hc⟩ => hn (Grid.unique hi hc).1
  rw [Finset.sum_congr rfl h]
  simp

lemma wall_zero (h : z.1.toAdd ∉ box e I) : wall g F s X z = 0 := by
  rw [wall, Profile.sum_apply]
  exact Finset.sum_eq_zero fun _ _ => column_zero _ fun ⟨_, hi⟩ => h (Grid.in_box hi)

lemma wall_fits : Fits e A I (wall g F s X) := by
  refine ⟨fun z => ?_, fun z => wall_zero _⟩
  by_cases hz : z.1.toAdd ∈ box e I
  · obtain ⟨a, i, hi⟩ := g.coverage hz
    obtain ⟨b, hb⟩ := (F.partition (l.mark z.2)).exists
    rw [wall_eval _ hi hb]
    split
    · exact (X a i b).property.2
    · exact A.pos.le
  rw [wall_zero _ hz]
  exact A.pos.le

lemma column_fits : Fits e A I (column g F a x) := by
  rw [← wall_singleton (fun _ => x)]
  exact wall_fits _

lemma wall_union (s t) : wall g F (s ∪ t) X = wall g F s X ⊔ wall g F t X := by
  ext z
  rw [Profile.sup_apply]
  by_cases hz : z.1.toAdd ∈ box e I
  · obtain ⟨a, i, hi⟩ := g.coverage hz
    obtain ⟨b, hb⟩ := (F.partition (l.mark z.2)).exists
    rw [wall_eval _ hi hb, wall_eval _ hi hb, wall_eval _ hi hb]
    by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [hs, ht, (X a i b).property.1]
  · rw [wall_zero _ hz, wall_zero _ hz, wall_zero _ hz, sup_idem]

lemma wall_le :
    wall g F s X ≤ (∑ a ∈ s, blank (A := A) g a ⊤).pull 1 := by
  intro z
  rw [wall, Profile.sum_apply, Profile.pull_apply, Profile.sum_apply]
  apply Finset.sum_le_sum
  intro a _
  refine (column_mono (show X a ≤ white ⊤ from le_top) z).trans ?_
  rw [column_white, Profile.pull_apply]

lemma Calibration.wall_mass {long} (r : Calibration A F g long) :
    (wall g F s X).mass = ∑ a ∈ s, (r.r a).mass (X a) := by
  rw [wall, Profile.mass_sum]
  exact Finset.sum_congr rfl fun _ _ => r.mass _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
