module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.Patch
import all OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Patch.PatchFill
import all OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.PatchWedge
import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Arc vs late sheet, complementary prefixes

Full-period Spring/Patch estimates (sharp area bounds via midpoint
transfer) recover even the desired cost of one arc against a **whole**
late sheet. As in `Skin.PatchWedge`, fill out the earlier veil, subtract
the area at the complement; now keep the whole later veil on one side
when restricting back to the given piece. The complementary overlap put
aside is still disjoint (both restricted on the earlier side).

The later profile really uses all labels uniformly over a whole shifted
period. The earlier completion here is not by fresh early fillers as in
the MS; it is matched filling in the interval of the given veil.
Further, this method uses spare width reduction upstream: each
**full period** itself suffices to fill the shrunk width, whence the
Spring opposition by midpoint (not Busemann maximization).

We use private lemmas of PatchFill/PatchWedge via `import all`. No change
to those upstream files at this stage of the project.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Digit

open Real Patch Skin

variable {G : Type} {P : PhaseData G} {l b : ℝ} {j : ℕ} {x : StepProfile G}

/-- Spread order uniformly in each row after shifting. -/
def spread (P : PhaseData G) (j : ℕ) (x : StepProfile G) :=
  ((((P.raw x).shift (j * P.L) (P.step ^ j)).comap P.row)).scale (P.e : ℝ)⁻¹

lemma spread_apply (s g) : spread P j x s g =
    (P.e : ℝ)⁻¹ * P.raw x (s - j * P.L) ((P.step ^ j).symm (P.row g)) := by
  simp [spread]

lemma support {u} (hx : x.support ≤ Band.Ico l u) :
    (spread P j x).support ≤ Band.Ico (l + j * P.L) (u + j * P.L) := by
  rintro ⟨s, g⟩ h
  change spread P j x s g ≠ 0 at h
  rw [spread_apply] at h
  have m : (s - j * P.L, (P.step ^ j).symm (P.row g)) ∈ (x.lump P.row).support :=
    right_ne_zero_of_mul h
  have hs : s - j * P.L ∈ Set.Ico l u :=
    x.lump_support P.row hx m
  exact ⟨le_sub_iff_add_le.mp hs.1, sub_lt_iff_lt_add.mp hs.2⟩

variable [Finite G]

lemma spread_mono {z} (hle : x ≤ z) : spread P j x ≤ spread P j z := by
  rw [StepProfile.le_iff]
  intro s g
  rw [spread_apply, spread_apply]
  exact mul_le_mul_of_nonneg_left (StepProfile.le_iff.mp (P.raw_mono hle) ..) (by positivity)

variable (hp : P.Valid)
include hp

lemma spread_raw (s r) : P.raw (spread P j x) s r =
    P.raw x (s - j * P.L) ((P.step ^ j).symm r) := by
  have he : 0 < (P.e : ℝ) := Nat.cast_pos.mpr hp.e_pos
  cases nonempty_fintype {g // P.row g = r}
  rw [PhaseData.raw, StepProfile.lump_fiber, tsum_fintype]
  have val (g : {g // P.row g = r}) : P.row g = r := g.property
  simp_rw [spread_apply, val]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    show Nat.card {g // P.row g = r} = _ from hp.card_fiber r,
    nsmul_eq_mul, mul_inv_cancel_left₀ he.ne']

lemma spread_veil (hx : P.Veil l b x) :
    P.Veil (l + j * P.L) b (spread P j x) where
  nonneg := hx.nonneg
  interval := by rw [add_right_comm]; exact support hx.interval
  flat s r := by rw [spread_raw hp]; apply hx.flat

omit [Finite G] in
lemma raw_b (hx : P.Veil l b x) (hf : P.Full b x) {s} (hs : s ∈ Set.Ico l (l + P.L)) (r) :
    P.raw x s r = b := by
  rw [← Patch.turn hx hp.L_pos hs, hf]

omit [Finite G] hp in
lemma sub_mem {s}
    (hs : s ∈ Set.Ico (l + j * P.L) (l + j * P.L + P.L)) :
    s - j * P.L ∈ Set.Ico l (l + P.L) := by
  rw [add_right_comm l _ P.L] at hs
  exact ⟨le_sub_iff_add_le.mpr hs.1, sub_lt_iff_lt_add.mpr hs.2⟩

lemma spread_full (hx : P.Veil l b x) (hf : P.Full b x) :
    P.Full b (spread P j x) := by
  intro s r
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hp.L_pos s (l + j * P.L)).exists
  rw [zsmul_eq_mul] at hi
  rw [← P.fold_period _ s r i, Patch.turn (spread_veil hp hx) hp.L_pos hi,
      spread_raw hp, raw_b hp hx hf (sub_mem hi)]

omit [Finite G] in
lemma uniform (hx : P.Veil l b x) (hf : P.Full b x) {s}
    (hs : s ∈ Set.Ico (l + j * P.L) (l + j * P.L + P.L)) (g) :
    spread P j x s g = b / P.e := by
  rw [spread_apply, raw_b hp hx hf (sub_mem hs), mul_comm, div_eq_mul_inv]

variable (hj : j ≠ 0)
include hj

lemma pair (hx : P.Veil l b x) :
    P.Cluster l j b (P.L / P.e) x (spread P j x) where
  left := hx
  right := spread_veil hp hx
  equal s r := by simp [spread_raw hp]
  nonneg := div_nonneg hp.L_pos.le (Nat.cast_nonneg _)
  contact := by
    intro s g h _ _ _
    exact .inr (by simp [PhaseData.cross, hj])

variable {R : Type} [Lattice R] [Ranked R] {S : Skin G R} (h : S.Good P b)
    {t T : ℝ} (ht : t ∈ Set.Icc 0 1) (hT : 0 ≤ T)

include h ht hT

omit hT in
lemma lower {u} (hx : P.Veil l b x)
    (hu : u ∈ Set.Icc l (l + P.L)) (hs : x.support ≤ Band.Ico l u)
    (hi : b * (P.L / P.e) * exp u ≤ T) :
    t * (1 - t) * (b * (P.L / P.e) * x.cost) ≤
    S.area (S.meet x (spread P j x) t T) :=
  (h.lower (pair hp hj hx) le_rfl ht ⟨hu.1, hu.2, hs, support hs⟩ hi).1

lemma high {z} (hx : P.Veil l b x) (hz : P.Veil l b z) (ha : P.Veil l b (x + z))
    (hf : P.Full b (x + z)) (hd : P.Apart x z)
    (hi : b * (P.L / P.e) * exp (l + P.L) ≤ T) :
    S.area (S.meet x (spread P j (x + z)) t T) ≤
    t * (1 - t) * (b * (P.L / P.e) * x.cost) := by
  let y := spread P j (x + z)
  let w := spread P j z
  -- Disjoint on the earlier side, both overlaps captured in the full pair.
  have parts : S.area (S.meet x y t T) + S.area (S.meet z w t T) ≤
      S.area (S.meet (x + z) y t T) := by
    refine Skin.Good.add_area
      (inf_le_inf_right _ (h.part_mono hx ha le_rfl ht le_self_add hT))
      (inf_le_inf (h.part_mono hz ha le_rfl ht le_add_self hT)
        (h.part_mono (spread_veil hp hz) (spread_veil hp ha) le_rfl
          (flip_unit ht) (spread_mono le_add_self) hT)) ?_
    exact le_trans (inf_le_inf (inf_le_left.trans (h.part hx le_rfl ht hT))
      (inf_le_left.trans (h.part hz le_rfl ht hT))) (h.apart hx hz ha le_rfl hd hT)
  have exact_pair : P.Exact j (P.L / P.e) (x + z) y := by
    intro s g k _ _ _
    simp [PhaseData.cross, hj]
  have bound := parts.trans
    (h.full (pair hp hj ha) le_rfl exact_pair hf (spread_full hp ha hf) ht hi)
  rw [StepProfile.cost_add, mul_add, mul_add] at bound
  have low := lower hp hj h ht hz ⟨le_add_of_nonneg_right hp.L_pos.le, le_rfl⟩ hz.interval hi
  exact le_of_add_le_add_right ((add_le_add le_rfl low).trans bound)

/-- Complementary overlap with an entire full shifted sheet. -/
public theorem late {u} (hx : P.Veil l b x)
    (hu : u ∈ Set.Icc l (l + P.L)) (hs : x.support ≤ Band.Ico l u) :
    let pay := t * (1 - t) * (b * (P.L / P.e) * x.cost)
    let m := l + j * P.L
    ∃ y, P.Veil m b y ∧ P.Full b y ∧
      (∀ s ∈ Set.Ico m (m + P.L), ∀ g, y s g = b / P.e) ∧
      S.area (S.meet x y t T) ≤ pay ∧
      (b * (P.L / P.e) * exp u ≤ T → pay ≤ S.area (S.meet x y t T)) := by
  choose σ hσ using hp.row_surj
  obtain ⟨z, p⟩ := exists_pad hx hp.L_pos σ hσ
  have vy := spread_veil (j := j) hp p.joined
  refine ⟨_, vy, spread_full hp p.joined p.full, fun _ => uniform hp p.joined p.full, ?_, ?_⟩
  · -- Use the whole period's height threshold at worst for the upper bound.
    refine le_trans ?_ (high hp hj h ht (hT.trans (le_max_left ..))
      hx p.veil p.joined p.full p.apart (le_max_right ..))
    exact sub_le_sub (rk_mono (inf_le_inf
      (h.depth_mono (prefix_veil hx ht)
        (mul_le_of_le_one_left hx.nonneg ht.2) hT (le_max_left ..))
      (h.depth_mono (prefix_veil vy (flip_unit ht))
        (mul_le_of_le_one_left vy.nonneg (flip_unit ht).2) hT (le_max_left ..)))) le_rfl
  · -- The lower bound has its own, potentially sharper, height threshold.
    intro hi
    refine (lower hp hj h ht hx hu hs hi).trans ?_
    exact sub_le_sub (rk_mono (inf_le_inf le_rfl
      (h.part_mono (spread_veil hp hx) vy le_rfl (flip_unit ht)
        (spread_mono le_self_add) hT))) le_rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Digit
