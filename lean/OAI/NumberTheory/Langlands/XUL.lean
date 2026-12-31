module

public import OAI.NumberTheory.Langlands.UltraLimit

/-!
# Abstract pointed metric ultralimits

For passing systems of structures to the limit (without assuming a specific construction
of the target type, or identifying it with a concrete limit).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped Topology NNReal

variable {ι : Type*}

/-- Pointed space `Y` is the metric ultralimit of the `X i` (scales multiplying distances),
via a binary relation saying which sequences represent which points. -/
structure XUL (u : Ultrafilter ι) (s : ι → ℝ≥0)
    (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)] [∀ i, Zero (X i)]
    (Y : Type*) [MetricSpace Y] [Zero Y] where
  Rep : ((i : ι) → X i) → Y → Prop
  zero : Rep 0 0
  tendsto_dist {x y p q} (h : Rep x p) (h' : Rep y q) :
    Tendsto (fun i => s i * dist (x i) (y i)) u (𝓝 (dist p q))
  exists_rep (p) : ∃ x, Rep x p
  exists_lim {x : (i : ι) → X i} (h : UltraBound u s 0 x) : ∃ p, Rep x p

namespace XUL

variable {u : Ultrafilter ι} {s : ι → ℝ≥0}
  {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, Zero (X i)]
  {Y : Type*} [MetricSpace Y] [Zero Y]
  {x y : (i : ι) → X i} {p q : Y}

variable (L : XUL u s X Y)

def seq (p : Y) := (L.exists_rep p).choose

lemma rep_seq (p) : L.Rep (L.seq p) p := (L.exists_rep p).choose_spec

open Classical in
/-- Take the limit; returns zero if the sequence is unbounded. -/
def lim (x : (i : ι) → X i) : Y :=
  if h : UltraBound u s 0 x then (L.exists_lim h).choose else 0

lemma rep_lim (h : UltraBound u s 0 x) : L.Rep x (L.lim x) := by
  rw [lim, dite_eq_left h]
  exact (L.exists_lim h).choose_spec

variable {L}

lemma Rep.dist (h : L.Rep x p) (k : L.Rep y q) :
    Tendsto (fun i => s i * dist (x i) (y i)) u (𝓝 (dist p q)) :=
  L.tendsto_dist h k

lemma Rep.bound (h : L.Rep x p) : UltraBound u s 0 x :=
  .of_tendsto (h.dist L.zero)

lemma Rep.eq_iff (h : L.Rep x p) (k : L.Rep y q) :
    p = q ↔ Tendsto (fun i => s i * Dist.dist (x i) (y i)) u (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun he => he ▸ h.dist k, tendsto_nhds_unique (h.dist k)⟩

lemma Rep.unique (h : L.Rep x p) (k : L.Rep x q) : p = q :=
  (h.eq_iff k).mpr (by simp)

lemma Rep.lim_eq (h : L.Rep x p) : L.lim x = p :=
  (L.rep_lim h.bound).unique h

lemma Rep.rep_iff (h : L.Rep x p) :
    L.Rep y p ↔ Tendsto (fun i => s i * Dist.dist (y i) (x i)) u (𝓝 0) := by
  refine ⟨fun k => (k.eq_iff h).mp rfl, fun h' => ?_⟩
  obtain ⟨q, k⟩ := L.exists_lim (h.bound.trans (.of_tendsto h'))
  rwa [← (k.eq_iff h).mpr h']

lemma Rep.congr (h : L.Rep x p) (h' : ∀ᶠ i in u, x i = y i) : L.Rep y p :=
  h.rep_iff.mpr (tendsto_const_nhds.congr' (h'.mono fun i hi => by simp [hi]))

/-- Witness the abstract property with the pointed ultralimit construction. -/
def ultraLimit (u : Ultrafilter ι) (s : ι → ℝ≥0)
    (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)] [∀ i, Zero (X i)] :
    XUL u s X (UltraLimit u s (0 : ∀ i, X i)) where
  Rep x p := UltraLimit.Represents x p
  zero := UltraLimit.represents_zero
  tendsto_dist h k := h.tendsto_dist k
  exists_rep := UltraLimit.exists_rep
  exists_lim h := ⟨_, UltraLimit.represents_mk _ h⟩

end XUL

end OAI.NumberTheory.Langlands
