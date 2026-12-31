module

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Metric ultralimits

`UltraLimit u s o` is the pointed ultralimit with scale `s` (distances *multiplied* by
`s i`). Construction and distance formula.

* `UltraBound u s o x`: scaled distance eventually bounded.
* `UltraLimit.mk x hx`: class of the sequence.
* `UltraLimit.Represents x p`: sequence `x` represents `p`. Recommended for saying
  this when a proof of boundedness is not a parameter.
* `UltraLimit.Represents.tendsto_dist`: distance formula in the limit (`Tendsto`).
* `UltraLimit.rep p`: some representative.

The type has a distinguished origin `0`, represented by `o`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace OAI.NumberTheory.Langlands

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- Scaled distance eventually bounded. Writes the sequence `x` last and
the basepoint `o` before it. -/
def UltraBound (u : Ultrafilter ι) (s : ι → ℝ≥0) (o x : ∀ i, X i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in u, s i * dist (x i) (o i) ≤ C

variable {u : Ultrafilter ι} {s : ι → ℝ≥0} {o x y z : ∀ i, X i}

namespace UltraBound

lemma refl (u : Ultrafilter ι) (s : ι → ℝ≥0) (x : ∀ i, X i) : UltraBound u s x x :=
  ⟨0, Eventually.of_forall (fun _ ↦ by simp)⟩

lemma symm (h : UltraBound u s x y) : UltraBound u s y x := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, h.mono fun i hi ↦ ?_⟩
  rwa [dist_comm]

lemma trans (h : UltraBound u s x y) (h' : UltraBound u s y z) : UltraBound u s x z := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, h'⟩ := h'
  refine ⟨D + C, ?_⟩
  filter_upwards [h, h'] with i hi hi'
  refine (mul_le_mul_of_nonneg_left (dist_triangle (z i) (y i) (x i)) (s i).coe_nonneg).trans ?_
  rw [mul_add]
  exact add_le_add hi' hi

lemma of_tendsto {C : ℝ} (h : Tendsto (fun i => s i * dist (x i) (o i)) u (𝓝 C)) :
    UltraBound u s o x :=
  let ⟨D, hD⟩ := exists_gt C
  ⟨D, h.eventually (ge_mem_nhds hD)⟩

lemma exists_tendsto (h : UltraBound u s o x) :
    ∃ C : ℝ, Tendsto (fun i => s i * dist (x i) (o i)) u (𝓝 C) := by
  obtain ⟨D, h⟩ := h
  obtain ⟨C, _, hC⟩ := (isCompact_Icc (a := 0) (b := D)).ultrafilter_le_nhds
    (u.map fun i => s i * dist (x i) (o i))
    (le_principal_iff.mpr (h.mono fun i hi ↦
      ⟨mul_nonneg (s i).coe_nonneg dist_nonneg, hi⟩))
  exact ⟨C, hC⟩

end UltraBound

namespace UltraLimit

/-- Bounded representatives of points in a metric ultralimit. -/
structure Sequence (u : Ultrafilter ι) (s : ι → ℝ≥0) (o : ∀ i, X i) where
  val : ∀ i, X i
  bound : UltraBound u s o val

instance : Dist (Sequence u s o) :=
  ⟨fun x y => limUnder u (fun i => s i * dist (x.val i) (y.val i))⟩

lemma Sequence.tendsto (x y : Sequence u s o) :
    Tendsto (fun i => s i * dist (x.val i) (y.val i)) u (𝓝 (dist x y)) :=
  tendsto_nhds_limUnder (y.bound.symm.trans x.bound).exists_tendsto

lemma Sequence.triangle (x y z : Sequence u s o) : dist x z ≤ dist x y + dist y z :=
  le_of_tendsto_of_tendsto (x.tendsto z) ((x.tendsto y).add (y.tendsto z)) <|
    Eventually.of_forall fun i => by
      dsimp
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (dist_triangle ..) (s i).coe_nonneg

instance : PseudoMetricSpace (Sequence u s o) where
  dist_self x := tendsto_nhds_unique (x.tendsto x) <| by simp
  dist_comm x y := tendsto_nhds_unique (x.tendsto y) <|
    (y.tendsto x).congr' (Eventually.of_forall fun i => by rw [dist_comm])
  dist_triangle := Sequence.triangle

end UltraLimit

/-- Pointed ultralimit with scaling. -/
def UltraLimit (u : Ultrafilter ι) (s : ι → ℝ≥0) (o : ∀ i, X i) :=
  SeparationQuotient (UltraLimit.Sequence u s o)

namespace UltraLimit

instance : MetricSpace (UltraLimit u s o) :=
  inferInstanceAs (MetricSpace (SeparationQuotient _))

/-- The point represented by a sequence at bounded distance from the origin. -/
def mk (x : ∀ i, X i) (h : UltraBound u s o x) : UltraLimit u s o :=
  SeparationQuotient.mk (Sequence.mk x h)

/-- A sequence represents a point in a metric ultralimit. -/
def Represents (x : ∀ i, X i) (p : UltraLimit u s o) : Prop :=
  ∃ h, mk x h = p

lemma represents_mk (x : ∀ i, X i) (h : UltraBound u s o x) : Represents x (mk x h) := ⟨h, rfl⟩

lemma exists_rep (p : UltraLimit u s o) : ∃ x, Represents x p := by
  change SeparationQuotient (Sequence u s o) at p
  obtain ⟨⟨x, h⟩, rfl⟩ := SeparationQuotient.surjective_mk p
  exact ⟨x, represents_mk x h⟩

/-- Some representative. -/
def rep (p : UltraLimit u s o) : ∀ i, X i := (exists_rep p).choose

lemma represents_rep (p : UltraLimit u s o) : Represents p.rep p :=
  (exists_rep p).choose_spec

instance : Zero (UltraLimit u s o) := ⟨mk o (.refl u s o)⟩

instance : Inhabited (UltraLimit u s o) := ⟨0⟩

lemma represents_zero : Represents o (0 : UltraLimit u s o) :=
  represents_mk o (.refl ..)

variable {p q : UltraLimit u s o}

lemma Represents.bound (h : Represents x p) : UltraBound u s o x :=
  h.choose

lemma Represents.mk_eq (h : Represents x p) : mk x h.bound = p :=
  h.choose_spec

lemma Represents.tendsto_dist (h : Represents x p) (h' : Represents y q) :
    Tendsto (fun i => s i * dist (x i) (y i)) u (𝓝 (dist p q)) := by
  obtain ⟨hx, rfl⟩ := h
  obtain ⟨hy, rfl⟩ := h'
  exact Sequence.tendsto ⟨x, hx⟩ ⟨y, hy⟩

lemma Represents.eq_iff (h : Represents x p) (h' : Represents y q) :
    p = q ↔ Tendsto (fun i => s i * dist (x i) (y i)) u (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun he => he ▸ h.tendsto_dist h', tendsto_nhds_unique (h.tendsto_dist h')⟩

lemma Represents.unique (h : Represents x p) (h' : Represents x q) : p = q :=
  h.mk_eq.symm.trans h'.mk_eq

lemma Represents.represents_iff (h : Represents x p) :
    Represents y p ↔ Tendsto (fun i => s i * dist (y i) (x i)) u (𝓝 0) := by
  constructor
  · intro hy
    exact (hy.eq_iff h).mp rfl
  · intro ht
    let hb := h.bound.trans (.of_tendsto ht)
    exact ⟨hb, ((represents_mk y hb).eq_iff h).mpr ht⟩

lemma Represents.congr (h : Represents x p) (hxy : ∀ᶠ i in u, x i = y i) :
    Represents y p := by
  refine h.represents_iff.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [hxy] with i hi
  simp [hi]

end UltraLimit
end OAI.NumberTheory.Langlands
