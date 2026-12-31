module

public import OAI.NumberTheory.Langlands.PagesDefs

/-!
# Staircases in pages

See also the stripe staircase comparison theorem.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

/-- Orientation for the staircase certificate: `.line` for row-line readings,
`.col` for co-hyperplane readings along columns. -/
inductive StairSide | line | col
  deriving DecidableEq

variable {Ω ι : Type}

open scoped Classical

/-- A page with four nested prefixes, positions in the last stripe (from `A` to `B`)
grouped by coordinates `ι`, and equipped with a staircase slope. -/
structure Stair (ι : Type) [Fintype ι] (P Q A B : Reading Ω) (height : ℝ) where
  D : Type
  [fin : Fintype D]
  page : Page Ω D
  pS : Set D
  qS : Set D
  aS : Set D
  bS : Set D
  p_eq : page.part pS = P.part
  q_eq : page.part qS = Q.part
  a_eq : page.part aS = A.part
  b_eq : page.part bS = B.part
  p_sub : pS ⊆ qS
  q_sub : qS ⊆ aS
  a_sub : aS ⊆ bS
  /-- Distribute the stripe digits among coordinates; value outside the stripe is ignored. -/
  seat : D → ι
  slope : D → ℝ
  slope_nonneg : 0 ≤ slope
  slope_supp : ∀ j ∉ bS, slope j = 0
  slope_le : ∀ j, slope j ≤ height

namespace Stair
attribute [instance] fin

variable [Fintype ι] {P Q A B : Reading Ω} {h : ℝ} (s : Stair ι P Q A B h)

def p : s.D → ℝ := s.pS.indicator 1
def q : s.D → ℝ := s.qS.indicator 1
def a : s.D → ℝ := s.aS.indicator 1
def b : s.D → ℝ := s.bS.indicator 1

def e (i : ι) (j : s.D) : ℝ :=
  if s.seat j = i then s.b j - s.a j else 0

/-- Scores built from the four prefixes. -/
def Pre (u : s.D → ℝ) : Prop :=
  ∃ t w x y : ℝ, 0 ≤ t ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧
    u = t • s.p + w • s.q + x • s.a + y • s.b

theorem sum_e : ∑ i, s.e i = s.b - s.a := by
  ext j
  simp only [e, Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.sub_apply]

theorem a_le_b : s.a ≤ s.b := by
  intro j
  by_cases hj : j ∈ s.aS
  · simp only [a, b, Set.indicator_of_mem hj, Set.indicator_of_mem (s.a_sub hj), le_refl]
  · simp only [a, b, Set.indicator_of_notMem hj]
    exact ite_nonneg zero_le_one le_rfl

theorem e_nonneg (i : ι) : 0 ≤ s.e i := fun j ↦
  ite_nonneg (sub_nonneg.mpr <| s.a_le_b j) le_rfl

theorem add_e_le (i : ι) : s.a + s.e i ≤ s.b := by
  rw [add_comm, ← le_sub_iff_add_le, ← s.sum_e]
  exact Finset.single_le_sum (fun j _ ↦ s.e_nonneg j) (Finset.mem_univ i)


theorem pre_zero : s.Pre 0 :=
  ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, by simp⟩

theorem pre_p : s.Pre s.p :=
  ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by simp⟩

theorem pre_q : s.Pre s.q :=
  ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by simp⟩

theorem pre_a : s.Pre s.a :=
  ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, le_rfl, by simp⟩

theorem pre_b : s.Pre s.b :=
  ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, zero_le_one, by simp⟩

variable {s} in
theorem Pre.add {u v : s.D → ℝ} (hu : s.Pre u) (hv : s.Pre v) : s.Pre (u + v) := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4, rfl⟩ := hu
  obtain ⟨_, _, _, _, k1, k2, k3, k4, rfl⟩ := hv
  exact ⟨_, _, _, _, add_nonneg h1 k1, add_nonneg h2 k2, add_nonneg h3 k3, add_nonneg h4 k4,
    by simp only [add_smul]; abel⟩

variable {s} in
theorem Pre.smul {u : s.D → ℝ} (hu : s.Pre u) {t : ℝ} (ht : 0 ≤ t) : s.Pre (t • u) := by
  obtain ⟨_, _, _, _, h1, h2, h3, h4, rfl⟩ := hu
  exact ⟨_, _, _, _, mul_nonneg ht h1, mul_nonneg ht h2, mul_nonneg ht h3, mul_nonneg ht h4,
    by simp only [smul_add, smul_smul]⟩

/-- `z` goes to `y` after adding the staircase (up to a metric cost).
We may first translate by any prefix scores `u` and increase the slope by prefix scores `v`. -/
def Lands (z : BookPoint Ω) (y : s.D → ℝ) (cost : ℝ) : Prop :=
  ∀ {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] (T : Book Ω X)
    {u v : s.D → ℝ}, s.Pre u → s.Pre v →
    dist (coneAdd (coneAdd (T z) (T (s.page.point u))) (T (s.page.point (s.slope + v))))
      (T (s.page.point (y + u + (s.slope + v)))) ^ 2 ≤ T.rate * cost

/-- Intended mask of the reading. -/
def mask (dir : StairSide) (i : ι) : s.D → ℝ :=
  match dir with
  | .line => s.a + s.e i
  | .col => s.b - s.e i

end Stair
end OAI.NumberTheory.Langlands
