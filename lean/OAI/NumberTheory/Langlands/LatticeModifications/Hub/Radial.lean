module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-!
# Ray prices

Geometry of travelling along a ray-price locus, using rational-width
centers and small phase displacements.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hub
open Lab Set Filter Topology

variable {ι : Type}

/-- Center `x`, relative height `h`. -/
def ray (h : ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) :=
  (-1 : ℝ) • rc + h • ic

@[simp]
lemma re_ray (h : ℝ) (x : ι → ℝ) : re (ray h x) = -x := by
  simp [ray]

@[simp]
lemma im_ray (h : ℝ) (x : ι → ℝ) : im (ray h x) = h • x := by
  simp [ray]

@[fun_prop]
lemma continuous_ray (h : ℝ) : Continuous (ray h (ι := ι)) :=
  (continuous_rc.const_smul _).add (continuous_ic.const_smul _)

variable {h : ℝ} {x : ι → ℝ} {L : Lab ι}

lemma ray_mem_tube (hx : L.Pos x) (hh : 0 < h) : ray h x ∈ L.tube := by
  rw [mem_tube, im_ray]; exact hx.smul hh

lemma ray_mem_ctube (hx : L.NN x) (hh : 0 ≤ h) : ray h x ∈ L.ctube := by
  rw [mem_ctube, im_ray]; exact hx.smul hh

/-- A family of valid grid calls whose prices are chain-connected
through small phase displacement. No preserved data required. -/
def Roams {C : TriCat} {α : Type*} (valid : α → Prop) (price : α → Price C) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∀ {P : α → Prop},
    (∀ a b, valid a → valid b → (price a).Disp (price b) ε → P a → P b) →
    ∀ {a b}, valid a → valid b → P a → P b

variable {C : TriCat} {α : Type*} {valid : α → Prop} {price : α → Price C}

lemma Roams.of_dense {s : Set (Price C)} (pc : IsPreconnected s)
    (inside : ∀ a, valid a → price a ∈ s) (dense : s ⊆ closure (price '' {a | valid a})) :
    Roams valid price := by
  intro ε epos P step a b va vb pa
  by_contra pb
  let r := ENNReal.ofReal (ε/2)
  have hp : 0 < ε / 2 := by positivity
  have rp : 0 < r := ENNReal.ofReal_pos.mpr hp
  let u (Q : α → Prop) := ⋃ a, ⋃ (_ : valid a ∧ Q a), Metric.eball (price a) r
  have uu Q : IsOpen (u Q) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_eball
  have hit Q {a} (va : valid a) (qa : Q a) : (s ∩ u Q).Nonempty :=
    ⟨_, inside a va, mem_iUnion₂.mpr ⟨a, ⟨va, qa⟩, by simpa [Metric.mem_eball]⟩⟩
  have cover : s ⊆ u P ∪ u (fun a => ¬P a) := by
    intro x hx
    obtain ⟨_, hx, t, ht, rfl⟩ := mem_closure_iff.mp (dense hx) (Metric.eball x r)
      Metric.isOpen_eball (by simpa [Metric.mem_eball])
    rw [Metric.mem_eball, edist_comm, ← Metric.mem_eball] at hx
    by_cases pt : P t
    · left; exact mem_iUnion₂.mpr ⟨t, ⟨ht, pt⟩, hx⟩
    · right; exact mem_iUnion₂.mpr ⟨t, ⟨ht, pt⟩, hx⟩
  obtain ⟨x, _, ha, hb⟩ := pc _ _ (uu _) (uu _) cover (hit P va pa) (hit _ vb pb)
  obtain ⟨i, ⟨vi, pi⟩, hi⟩ := mem_iUnion₂.mp ha
  obtain ⟨j, ⟨vj, pj⟩, hj⟩ := mem_iUnion₂.mp hb
  refine pj (step i j vi vj ?_ pi)
  rw [Metric.mem_eball, edist_comm] at hi
  obtain ⟨e, d, de⟩ := Price.edist_lt_iff.mp ((edist_triangle _ x _).trans_lt
    (ENNReal.add_lt_add hi (Metric.mem_eball.mp hj)))
  unfold r at de
  rw [← ENNReal.ofReal_add hp.le hp.le, add_halves,
    ENNReal.ofReal_lt_ofReal_iff epos] at de
  exact d.disp.mono de.le

/-- Grid calls at radial prices, including possible boundary
width labels whose price has been interior-lifted into `s`.
Only rational centers in `s` must be available as calls. -/
lemma Roams.ray {P : L.Chart C} {d : ℕ} (bench : P.Bench d)
    {s : Set (ι → ℝ)} (op : IsOpen s) (cv : Convex ℝ s)
    (pos : ∀ x ∈ s, L.Pos x) (hh : 0 < h)
    (inside : ∀ a, valid a → ∃ x ∈ s, P.price (Hub.ray h x) = price a)
    (all : ∀ x : ι → ℚ, qr x ∈ s → ∃ a, valid a ∧ P.price (Hub.ray h (qr x)) = price a) :
    Roams valid price := by
  let f := P.price ∘ Hub.ray h
  have cont : ContinuousOn f s :=
    bench.cont.comp (continuous_ray h).continuousOn fun x hx => ray_mem_tube (pos x hx) hh
  apply Roams.of_dense (cv.isPreconnected.image f cont) inside
  rintro _ ⟨x, hx, rfl⟩
  have m := mem_closure_image ((cont x hx).continuousAt (op.mem_nhds hx))
    (op.inter_closure ⟨hx, dense_qr x⟩)
  refine closure_mono ?_ m
  rintro _ ⟨_, ⟨hy, y, rfl⟩, rfl⟩
  obtain ⟨a, va, e⟩ := all y hy
  exact ⟨a, va, e.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hub
