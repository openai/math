module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Tile
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Real

/-!
# Stage and stripe geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter

open MeasureTheory Set
open scoped Pointwise Topology


variable {ι : Type} [Fintype ι]
  {S : Set (ι → ℝ)} {B g : ℝ} {D : ℝ}

def stripe (S : Set (ι → ℝ)) (B D : ℝ) :=
  (S ∩ Tile ι B) \ (Tile ι (B - D))

def target (S : Set (ι → ℝ)) (B : ℝ) :=
  (S ∩ Tile ι B)ᶜ

def lane (j : ι) (g : ℝ) := {x : ι → ℝ | x j < g}

open Classical in
noncomputable def tip (j : ι) (g : ℝ) : ι → ℝ := Pi.single j g

lemma stripe_meas (hs : MeasurableSet S) : MeasurableSet (stripe S B D) :=
  (hs.inter Tile.meas).diff Tile.meas
lemma target_meas (hs : MeasurableSet S) : MeasurableSet (target S B) :=
  (hs.inter Tile.meas).compl
omit [Fintype ι] in
lemma lane_meas {j : ι} : MeasurableSet (lane j g) :=
  measurableSet_lt (measurable_pi_apply j) measurable_const

lemma stripe_sub : stripe S B D ⊆ S := fun _ hx => hx.1.1
lemma off_sub : Sᶜ ⊆ target S B := compl_subset_compl.mpr inter_subset_left

@[simp]
lemma stripe_zero : stripe S B 0 = ∅ := by
  simp only [stripe, sub_zero]
  exact sdiff_eq_empty.mpr inter_subset_right


variable (j : ι)

omit [Fintype ι] in
lemma tip_nonneg (hg : 0 ≤ g) : 0 ≤ tip j g := by
  classical
  intro i
  simp [tip, Pi.single_apply]
  split <;> simp [hg]

omit [Fintype ι] in
@[simp] lemma tip_axis : tip j g j = g := by classical simp [tip]
lemma tip_sum : dotProduct 1 (tip j g) = g := by classical simp [tip]

private lemma tile_closure (hg : 0 < g) :
    closure (interior (Tile ι g)) = closure (Tile ι g) := by
  apply Tile.convex.closure_interior_eq_closure_of_nonempty_interior
  by_contra hn
  have hz : volume (Tile ι g) = 0 := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using
      (show ∀ᵐ y ∂volume, ¬ y ∈ Tile ι g from
        (Tile.ae_interior ι g).mono fun _ h hy => hn ⟨_, h hy⟩)
  exact (Tile.size_pos (ι:=ι) hg).ne' (by simp [measureReal_def, hz])

lemma zero_closure (hg : 0 < g) :
    (0 : ι → ℝ) ∈ closure (interior (Tile ι g)) := by
  rw [tile_closure hg]
  exact subset_closure ⟨le_rfl, by simpa⟩

lemma tip_closure (hg : 0 < g) : tip j g ∈ closure (interior (Tile ι g)) := by
  rw [tile_closure hg]
  have lim : Tendsto (fun t : ℝ => t • tip j g) (𝓝[<] 1) (𝓝 (tip j g)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (tendsto_id (x := 𝓝 (1:ℝ))).smul_const (tip j g)
  refine mem_closure_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  refine ⟨smul_nonneg ht.1.le (tip_nonneg _ hg.le), ?_⟩
  rw [dotProduct_smul, tip_sum, smul_eq_mul]
  exact mul_lt_of_lt_one_left hg ht.2


omit [Fintype ι] in
@[simp] lemma tip_zero : tip j 0 = 0 := by classical simp [tip]

lemma tip_in (hg : 0 < g) {w : ℝ} (hw : 0 ≤ w) (le : w ≤ g) :
    tip j w ∈ closure (interior (Tile ι g)) := by
  rcases le.eq_or_lt with rfl | l
  · exact tip_closure j hg
  rw [tile_closure hg]
  exact subset_closure ⟨tip_nonneg j hw, by rwa [tip_sum]⟩

lemma stripe_low {x : ι → ℝ} (hs : x ∈ S) (hx : x ∈ Tile ι B)
    (safe : x + tip j g ∈ S) (hg : 0 ≤ g)
    (h : x + tip j g ∈ target S (B-D+g)) :
    x ∈ stripe S B D := by
  refine ⟨⟨hs,hx⟩, fun bad => h ⟨safe, add_nonneg hx.1 (tip_nonneg j hg), ?_⟩⟩
  rw [dotProduct_add, tip_sum]
  exact add_lt_add_left bad.2 _

lemma stripe_high {x : ι → ℝ} (hs : x ∈ stripe S B D)
    {R} (le : R ≤ B-D+g) :
    x + tip j g ∈ target S R := by
  intro h
  have h' := h.2.2.trans_le le
  rw [dotProduct_add, tip_sum] at h'
  exact hs.2 ⟨hs.1.2.1, by linarith only [h']⟩

lemma lane_side {x : ι → ℝ} (hx : x ∈ Tile ι B) :
    x + tip j g ∈ (lane j g)ᶜ := by
  simp [lane]
  exact hx.1 j


def SafeTip (S : Set (ι → ℝ)) (B D : ℝ) (i : ι) : Prop :=
  ∀ d ≤ D, ∀ g x, x ∈ stripe S B d → x + tip i g ∈ S

lemma safe_lane (hn : g ≤ B - D) :
    ∃ i, SafeTip (lane j g) B D i := by
  classical
  rcases subsingleton_or_nontrivial ι with h|h
  · refine ⟨j, fun k hk _ x hx => False.elim (hx.2 ⟨hx.1.2.1, ?_⟩)⟩
    have : Unique ι := ⟨⟨j⟩, fun _ => Subsingleton.elim ..⟩
    have : dotProduct 1 x = x j := by
      simp [dotProduct, show (default : ι) = j from Subsingleton.elim ..]
    exact this.trans_lt ((show x j < g from hx.1.1).trans_le (hn.trans (by gcongr)))
  · obtain ⟨i, hij⟩ := exists_ne j
    exact ⟨i, fun _ _ v x hx => by
      change (x + tip i v) j < g
      simpa [tip, hij.symm] using (show x j < g from hx.1.1)⟩


lemma lane_volume (hg : 0 < g) :
    volume.real (lane j g ∩ Tile ι B) =
      volume.real (Tile ι B) - volume.real (Tile ι (B-g)) := by
  classical
  have eq : Tile ι B \ lane j g = tip j g +ᵥ Tile ι (B-g) := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    change (_ ∧ ¬ x j < g) ↔ (0 ≤ x - tip j g ∧ _)
    rw [dotProduct_sub, tip_sum, sub_lt_sub_iff_right, sub_nonneg, not_lt]
    constructor
    · rintro ⟨⟨hx, h⟩, hj⟩
      refine ⟨fun i => ?_, h⟩
      by_cases hij : i = j
      · simpa [hij]
      · simpa [tip, hij] using hx i
    · rintro ⟨hx,h⟩
      exact ⟨⟨(tip_nonneg _ hg.le).trans hx,h⟩, by simpa using hx j⟩
  rw [inter_comm, ← sdiff_sdiff_right_self,
    measureReal_sdiff sdiff_subset (Tile.meas.diff lane_meas) Tile.small.ne, eq,
    measureReal_def, measureReal_def, measure_vadd]
  rfl


lemma stripe_volume (hs : MeasurableSet S) (hg : 0 ≤ D) :
    volume.real (stripe S B D ∩ Tile ι B) =
      volume.real (S ∩ Tile ι B) - volume.real (S ∩ Tile ι (B-D)) := by
  have sub : Tile ι (B-D) ⊆ Tile ι B := Tile.mono (sub_le_self _ (by positivity))
  have : stripe S B D ∩ Tile ι B = (S ∩ Tile ι B) \ (S ∩ Tile ι (B-D)) := by
    unfold stripe
    grind
  rw [this]
  exact measureReal_sdiff (inter_subset_inter_right _ sub) (hs.inter Tile.meas)
    ((measure_mono inter_subset_right).trans_lt Tile.small).ne

end OAI.NumberTheory.Langlands.LatticeModifications.Hum
