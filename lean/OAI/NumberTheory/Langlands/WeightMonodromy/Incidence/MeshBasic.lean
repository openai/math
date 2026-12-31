module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Seg.Partition
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale
import Mathlib.Algebra.BigOperators.Field

/-!
# Basic mesh geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real

variable {L ι : Type*}

namespace Side

theorem density_le (Q : Side L) [Finite L] : Q.density ≤ 1 := by
  have h : Q.S.card ≤ Nat.card L := by
    let := Fintype.ofFinite L
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

namespace Good

variable {Q : Side L} (h : Q.Good)
include h

theorem card_pos : 0 < (Q.S.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr h.labels

variable [Finite L]

theorem natCard_pos : 0 < (Nat.card L : ℝ) := by
  have : Nonempty L := ⟨h.labels.choose⟩
  exact_mod_cast Nat.card_pos

theorem density_pos : 0 < Q.density := div_pos h.card_pos h.natCard_pos

theorem horiz_pos : 0 < Q.horiz := mul_pos h.pos.span_pos h.density_pos

theorem vert_pos : 0 < Q.vert := mul_pos h.pos.cost_pos h.density_pos

theorem horiz_le : Q.horiz ≤ Q.I.span :=
  mul_le_of_le_one_right h.pos.span_pos.le Q.density_le

theorem vert_le : Q.vert ≤ Q.I.cost :=
  mul_le_of_le_one_right h.pos.cost_pos.le Q.density_le

theorem vert_lt_exp_hi : Q.vert < exp Q.I.hi :=
  h.vert_le.trans_lt Q.I.cost_lt_exp_hi

theorem lowOrd_pos {d : ℝ} (hd : 0 < d) : 0 < Q.lowOrd d := div_pos hd h.vert_pos

theorem highOrd_pos {H : ℝ} (hH : 0 < H) : 0 < Q.highOrd H := div_pos hH h.horiz_pos

theorem lowOrd_mul_vert (d : ℝ) : Q.lowOrd d * Q.vert = d :=
  div_mul_cancel₀ _ h.vert_pos.ne'

theorem highOrd_mul_horiz (H : ℝ) : Q.highOrd H * Q.horiz = H :=
  div_mul_cancel₀ _ h.horiz_pos.ne'

end Good

theorem Good.mesh {Q : Side L} (h : Q.Good) (cuts : Finset ℝ) :
    (Q.mesh cuts).Good :=
  ⟨h, Q.I.partition_cells _⟩

theorem mesh_clear (Q : Side L) {cuts : Finset ℝ} {t : ℝ} (ht : t ∈ cuts) :
    (Q.mesh cuts).Clear t :=
  fun i => Seg.cells_clear i.2 (Finset.mem_union_right _ ht)

end Side

namespace Meshed

variable (Q : Meshed L ι)

/-- Horizontal mass of a vertex (`mass` in Restrictions). -/
def breadth (w : ℝ) (z : Q.Vert) : ℝ :=
  w * (Q.seg z).span / Nat.card L

/-- Vertical mass of a vertex (`cost` in Restrictions). -/
def cost (w : ℝ) (z : Q.Vert) : ℝ :=
  w * (Q.seg z).cost / Nat.card L

theorem label_mem (z : Q.Vert) : Q.label z ∈ Q.S := z.2.2

variable {Q} {η : ℝ}

theorem Fine.seg_span (h : Q.Fine η) (z : Q.Vert) : (Q.seg z).span ≤ η := h _

theorem Fine.mono (h : Q.Fine η) {δ : ℝ} (he : η ≤ δ) : Q.Fine δ :=
  fun i => (h i).trans he

theorem Quality.good {R : ℝ} (h : Q.Quality R η) (hg : Q.toSide.Good) : Q.Good :=
  ⟨hg, h.partition⟩

theorem Quality.mono {R R' η' : ℝ} (h : Q.Quality R η)
    (hr : R ≤ R') (he : η ≤ η') : Q.Quality R' η' where
  partition := h.partition
  fine := h.fine.mono he
  count := h.count.trans (exp_le_exp.mpr (by gcongr))

namespace Good

variable (h : Q.Good)
include h

theorem seg_pos (z : Q.Vert) : (Q.seg z).Pos := h.partition.pos z.1
theorem seg_le (z : Q.Vert) : Q.seg z ≤ Q.I := h.partition.le z.1

theorem cover {s : ℝ} (hs : s ∈ Q.I) {g : L} (hg : g ∈ Q.S) :
    ∃ z, s ∈ Q.seg z ∧ Q.label z = g :=
  let ⟨i, hi⟩ := h.partition.cover hs
  ⟨(i, ⟨g, hg⟩), hi, rfl⟩

theorem unique {z z' : Q.Vert} (hhit : (Q.seg z).Hit (Q.seg z'))
    (hg : Q.label z = Q.label z') : z = z' :=
  Prod.ext (h.partition.unique hhit) (Subtype.ext hg)

variable {v w : ℝ}

theorem lowMass_pos (hv : 0 < v) (z : Q.Vert) : 0 < Q.lowMass v z :=
  div_pos (mul_pos hv (div_pos (h.seg_pos z).cost_pos h.pos.cost_pos)) h.card_pos

theorem highMass_pos (hv : 0 < v) (z : Q.Vert) : 0 < Q.highMass v z :=
  div_pos (mul_pos hv (div_pos (h.seg_pos z).span_pos h.pos.span_pos)) h.card_pos

theorem breadth_nonneg (hw : 0 ≤ w) (z : Q.Vert) : 0 ≤ Q.breadth w z :=
  div_nonneg (mul_nonneg hw (h.seg_pos z).span_pos.le) (Nat.cast_nonneg _)

theorem cost_nonneg (hw : 0 ≤ w) (z : Q.Vert) : 0 ≤ Q.cost w z :=
  div_nonneg (mul_nonneg hw (h.seg_pos z).cost_pos.le) (Nat.cast_nonneg _)

theorem breadth_pos [Finite L] (hw : 0 < w) (z : Q.Vert) : 0 < Q.breadth w z :=
  div_pos (mul_pos hw (h.seg_pos z).span_pos) h.natCard_pos

theorem cost_pos [Finite L] (hw : 0 < w) (z : Q.Vert) : 0 < Q.cost w z :=
  div_pos (mul_pos hw (h.seg_pos z).cost_pos) h.natCard_pos

theorem cost_eq (w : ℝ) (z : Q.Vert) :
    Q.cost w z = Q.breadth w z * exp (Q.seg z).rep := by
  rw [cost, ← (h.seg_pos z).rep_mul, breadth]
  ring

theorem lowMass_eq [Finite L] (s : Scale) (z : Q.Vert) :
    Q.lowMass s.vol z = s.H * Q.cost (Q.lowOrd s.d) z := by
  unfold lowMass Scale.vol cost Side.lowOrd Side.vert Side.density
  field_simp [h.natCard_pos.ne', h.card_pos.ne', h.pos.cost_pos.ne']

theorem highMass_eq [Finite L] (s : Scale) (z : Q.Vert) :
    Q.highMass s.vol z = s.d * Q.breadth (Q.highOrd s.H) z := by
  unfold highMass Scale.vol breadth Side.highOrd Side.horiz Side.density
  field_simp [h.natCard_pos.ne', h.card_pos.ne', h.pos.span_pos.ne']

variable [Fintype ι]

omit h in
private lemma sum_seg (f : Seg → ℝ) :
    ∑ z : Q.Vert, f (Q.seg z) = Q.S.card * ∑ i, f (Q.cell i) := by
  rw [Fintype.sum_prod_type]
  simp only [seg, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    Finset.mul_sum]

theorem sum_seg_cost :
    ∑ z : Q.Vert, (Q.seg z).cost = Q.S.card * Q.I.cost := by
  rw [sum_seg, h.partition.sum_cost h.pos]

theorem sum_seg_span :
    ∑ z : Q.Vert, (Q.seg z).span = Q.S.card * Q.I.span := by
  rw [sum_seg, h.partition.sum_span h.pos]

theorem sum_lowMass (v : ℝ) : ∑ z, Q.lowMass v z = v := by
  unfold lowMass
  rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, h.sum_seg_cost]
  field_simp [h.card_pos.ne', h.pos.cost_pos.ne']

theorem sum_highMass (v : ℝ) : ∑ z, Q.highMass v z = v := by
  unfold highMass
  rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, h.sum_seg_span]
  field_simp [h.card_pos.ne', h.pos.span_pos.ne']

theorem sum_breadth (w : ℝ) : ∑ z, Q.breadth w z = w * Q.horiz := by
  unfold breadth Side.horiz Side.density
  rw [← Finset.sum_div, ← Finset.mul_sum, h.sum_seg_span]
  ring

theorem sum_cost (w : ℝ) : ∑ z, Q.cost w z = w * Q.vert := by
  unfold cost Side.vert Side.density
  rw [← Finset.sum_div, ← Finset.mul_sum, h.sum_seg_cost]
  ring

end Good
end Meshed
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
