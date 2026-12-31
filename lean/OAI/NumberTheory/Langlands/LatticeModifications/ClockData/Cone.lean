module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chassis
public import Mathlib.Analysis.Convex.Basic

/-!
# Rectangular depth cones

The admissible depths for local boxes (P4 §§39, 42). Coordinates are
`Osc` indices (one per dimension of each panel). We support arbitrary
partial precedence requirements on legs; at a wall one may impose only
those common to both orders.

Besides the cone with margin `0`, we use absolute interiors with all
inequalities strengthened by a fixed positive margin.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

variable {Leg : Type} (c : ClockData Leg)

/-- Precedence in a list. -/
def Earlier (l : List Leg) (i j : Leg) : Prop :=
  [i,j].Sublist l

lemma Earlier.apply {l : List Leg} {i j} (h : Earlier l i j)
    {r : Leg → Leg → Prop} (hr : l.Pairwise r) : r i j := by
  exact (List.pairwise_cons.mp (hr.sublist h)).1 j (by simp)

/-- Box depths, with a margin in every inequality. `dropCone ..` is
the open cone. -/
structure Drop (p : ℝ) (prec : Leg → Leg → Prop) (ε : ℝ) (z : c.Osc → ℝ) : Prop where
  pos (i) : ε < z i
  leg {i j} (h : prec i j) (k l) : ε < z ⟨.inl i, k⟩ - z ⟨.inl j, l⟩
  cut (i j k l) : ε < p * z ⟨.inl i, k⟩ - z ⟨.inl j, l⟩

def dropCone (p : ℝ) (prec : Leg → Leg → Prop) : Set (c.Osc → ℝ) :=
  {z | c.Drop p prec 0 z}

variable {c} {p : ℝ} {prec : Leg → Leg → Prop} {ε δ : ℝ} {z w : c.Osc → ℝ}

@[simp] lemma mem_dropCone : z ∈ c.dropCone p prec ↔ c.Drop p prec 0 z := Iff.rfl

lemma Drop.mono_margin (h : c.Drop p prec ε z) (hle : δ ≤ ε) :
    c.Drop p prec δ z :=
  ⟨fun i ↦ hle.trans_lt (h.pos i),
   fun h' k l ↦ hle.trans_lt (h.leg h' k l),
   fun i j k l ↦ hle.trans_lt (h.cut i j k l)⟩

lemma Drop.mono_prec (h : c.Drop p prec ε z) {prec' : Leg → Leg → Prop}
    (hle : ∀ ⦃i j⦄, prec' i j → prec i j) :
    c.Drop p prec' ε z :=
  ⟨h.pos, fun h' ↦ h.leg (hle h'), h.cut⟩

lemma Drop.add (h : c.Drop p prec ε z) (g : c.Drop p prec δ w) :
    c.Drop p prec (ε+δ) (z+w) where
  pos i := add_lt_add (h.pos i) (g.pos i)
  leg h' k l := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact add_lt_add (h.leg h' k l) (g.leg h' k l)
  cut i j k l := by
    rw [Pi.add_apply, Pi.add_apply, mul_add, add_sub_add_comm]
    exact add_lt_add (h.cut i j k l) (g.cut i j k l)


lemma Drop.add_const (h : c.Drop p prec ε z) (hp : 1 ≤ p) (hδ : 0 ≤ δ) :
    c.Drop p prec ε (z + fun _ ↦ δ) where
  pos i := (h.pos i).trans_le (le_add_of_nonneg_right hδ)
  leg h' k l := by
    simpa using h.leg h' k l
  cut i j k l := by
    rw [Pi.add_apply, Pi.add_apply, mul_add, add_sub_add_comm]
    exact (h.cut i j k l).trans_le
      (le_add_of_nonneg_right (sub_nonneg.mpr (le_mul_of_one_le_left hδ hp)))

lemma Drop.smul (h : c.Drop p prec ε z) (hδ : 0 < δ) :
    c.Drop p prec (δ * ε) (δ • z) where
  pos i := mul_lt_mul_of_pos_left (h.pos i) hδ
  leg h' k l := by
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sub] using
      mul_lt_mul_of_pos_left (h.leg h' k l) hδ
  cut i j k l := by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm p δ, ← mul_sub] using
      mul_lt_mul_of_pos_left (h.cut i j k l) hδ

lemma Drop.add_dir (h : c.Drop p prec ε z) (g : w ∈ c.dropCone p prec) :
    c.Drop p prec ε (z+w) :=
  add_zero ε ▸ h.add g

lemma smul_dropCone (h : z ∈ c.dropCone p prec) (hδ : 0 < δ) :
    δ • z ∈ c.dropCone p prec := by
  simpa using Drop.smul h hδ


lemma convex_drop : Convex ℝ {z | c.Drop p prec ε z} := by
  rintro z hz w hw a b ha hb h
  rcases eq_or_lt_of_le ha with h0|h0
  · subst a; simpa [show b = 1 by simpa using h]
  rcases eq_or_lt_of_le hb with h1|h1
  · subst b; simpa [show a = 1 by simpa using h]
  change c.Drop p prec ε _
  simpa only [← add_mul, h, one_mul] using (Drop.smul hz h0).add (Drop.smul hw h1)

lemma convex_dropCone : Convex ℝ (c.dropCone p prec) := convex_drop

section

open Filter

variable [Finite Leg]

lemma Drop.eventually (h : c.Drop p prec ε z)
    {I : Type*} {l : Filter I} {ε' p' : I → ℝ} {z' : I → c.Osc → ℝ}
    (hp : Tendsto p' l (nhds p)) (hε : Tendsto ε' l (nhds ε))
    (hz : Tendsto z' l (nhds z)) :
    ∀ᶠ i in l, c.Drop (p' i) prec (ε' i) (z' i) := by
  rw [tendsto_pi_nhds] at hz
  have h1 : ∀ᶠ t in l, ∀ i, ε' t < z' t i := by
    rw [eventually_all]
    exact fun i ↦ hε.eventually_lt (hz _) (h.pos i)
  have h2 : ∀ᶠ t in l, ∀ i j, prec i j → ∀ k m,
      ε' t < z' t ⟨.inl i, k⟩ - z' t ⟨.inl j, m⟩ := by
    simp only [eventually_all]
    intro i j h' k m
    exact hε.eventually_lt ((hz _).sub (hz _)) (h.leg h' k m)
  have h3 : ∀ᶠ t in l, ∀ i j k m, ε' t < p' t * z' t ⟨.inl i, k⟩ - z' t ⟨.inl j, m⟩ := by
    simp only [eventually_all]
    exact fun i j k m ↦ hε.eventually_lt ((hp.mul (hz _)).sub (hz _)) (h.cut i j k m)
  filter_upwards [h1, h2, h3] with t h1' h2' h3'
  exact ⟨h1', fun h' ↦ h2' _ _ h', h3'⟩

lemma isOpen_drop : IsOpen {z | c.Drop p prec ε z} :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦
    (Drop.eventually h tendsto_const_nhds tendsto_const_nhds tendsto_id)

lemma isOpen_dropCone : IsOpen (c.dropCone p prec) := isOpen_drop

lemma Drop.exists_gt (h : c.Drop p prec ε z) :
    ∃ δ, ε < δ ∧ c.Drop p prec δ z := by
  have h1 : ∀ᶠ δ in nhdsWithin ε (Set.Ioi ε), c.Drop p prec δ z :=
    h.eventually tendsto_const_nhds nhdsWithin_le_nhds tendsto_const_nhds
  exact (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.and h1).exists

end

variable (c)

/-- Depths constant within panels. -/
def spreadAxes (w : c.Panel → ℝ) (i : c.Osc) := w i.1

variable {c}

lemma Native.spreadAxes {l : List Leg} {p : ℕ} {w : c.Panel → ℝ} (h : c.Native p l w) :
    c.spreadAxes w ∈ c.dropCone p (Earlier l) :=
  ⟨fun _ ↦ h.pos _, fun h' _ _ ↦ sub_pos.mpr (h'.apply h.pairwise),
    fun i j _ _ ↦ sub_pos.mpr (h.ratio i j)⟩
