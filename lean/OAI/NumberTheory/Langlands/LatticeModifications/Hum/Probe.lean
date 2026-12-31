module

import Mathlib.MeasureTheory.Group.Integral

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Aperture
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Tile

/-!
# The low-density probe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter Mirror
open scoped Ac ENNReal

open Crystal
open scoped BigOperators
open MeasureTheory Set
open scoped Topology
variable {ι J : Type} [Fintype ι] [Fintype J] {o : Order (Fintype.card ι)}

def ink (r : ℝ) (x : ι → ℝ) : ℝ := (Tile ι r).indicator (fun _ => 1) x

lemma ink_integrable (r : ℝ) : Integrable (ink (ι := ι) r) :=
  (integrable_indicator_iff Tile.meas).mpr (integrableOn_const Tile.small.ne)

lemma integral_ink [Nonempty ι] {r : ℝ} (hr : 0 ≤ r) :
    (∫ x : ι → ℝ, ink r x) = vol (Fintype.card ι) r := by
  unfold ink
  rw [integral_indicator Tile.meas, setIntegral_const, smul_eq_mul, mul_one]
  exact Tile.size hr

lemma Paint.le_ink {p : (ι → ℝ) → ℝ} {r} (hp : Paint p r) (x : ι → ℝ) :
    p x ≤ ink r x := by
  by_cases h : x ∈ Tile ι r
  · rw [ink, indicator_of_mem h]
    exact hp.le_one _
  · rw [ink, indicator_of_notMem h, hp.zero x h]

lemma Paint.integrable {p : (ι → ℝ) → ℝ} {r} (hp : Paint p r) : Integrable p :=
  (ink_integrable r).mono' hp.meas.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg x)]; exact hp.le_ink _)

lemma avgIntegrable {f : J → (ι → ℝ) → ℝ} (hf : ∀ j, Integrable (f j)) :
    Integrable (fun x => 𝔼 j, f j x) := by
  simp_rw [Finset.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ (fun j _ => hf j)).div_const _

lemma avg_integral {f : J → (ι → ℝ) → ℝ} (hf : ∀ j, Integrable (f j)) :
    (∫ x, 𝔼 j, f j x) = 𝔼 j, ∫ x, f j x := by
  simp_rw [Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun j _ => hf j)]

def peep (Q : Aperture ι) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) (r : ℝ) :=
  ⨍ v in Q.packet x r, p v

def Clear (Q : Aperture ι) (p : (ι → ℝ) → ℝ) (x : ι → ℝ) : Prop :=
  Tendsto (peep Q p x) (𝓝[>] 0) (𝓝 (p x))

lemma Paint.clear {p : (ι → ℝ) → ℝ} {r} (hp : Paint p r) (Q : Aperture ι) :
    ∀ᵐ x ∂volume, Clear Q p x :=
  Q.ae_differentiate hp.integrable.locallyIntegrable


namespace Surface

variable [Nonempty J] {b : Belt o}
  {px py : J → (ι → ℝ) → ℝ} {pz : (ι → ℝ) → ℝ}
  {Q : Aperture ι} (S : Surface b px py pz Q)
include S

lemma probe :
    ∃ y ∈ interior (Tile ι (o.tip * o.b)),
      (∀ j, Clear Q (py j) y) ∧ (𝔼 j, py j y) < o.margin := by
  by_contra! h
  let a := o.tip * o.b
  have : Nonempty ι := Fintype.card_pos_iff.mp o.pos
  have ha := mul_pos o.tip_pos o.b_pos
  have hi := fun j => (S.y j).integrable
  have hc : ∀ᵐ y ∂volume, ∀ j, Clear Q (py j) y := ae_all_iff.mpr fun j => (S.y j).clear Q
  apply lt_irrefl (o.margin / 2 * vol (Fintype.card ι) a)
  calc
    _ < o.margin * vol (Fintype.card ι) a :=
      mul_lt_mul_of_pos_right (half_lt_self o.margin_pos) (vol_pos ha)
    _ = ∫ x : ι → ℝ, o.margin * ink a x := by rw [integral_const_mul, integral_ink ha.le]
    _ ≤ ∫ x, 𝔼 j, py j x := by
      refine integral_mono_ae ((ink_integrable a).const_mul _) (avgIntegrable hi) ?_
      filter_upwards [Tile.ae_interior ι a, hc] with x hx hc'
      by_cases ha : x ∈ Tile ι a
      · rw [ink, indicator_of_mem ha, mul_one]
        exact h x (hx ha) hc'
      · rw [ink, indicator_of_notMem ha, mul_zero]
        exact Finset.expect_nonneg fun j _ => (S.y j).nonneg x
    _ ≤ _ := by
      rw [avg_integral hi]
      exact Finset.expect_le Finset.univ_nonempty fun j _ => S.charge _


lemma pair_peep :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ x y t, 0 < t →
    Q.packet x (a*t) ⊆ interior (Tile ι b.r) → Q.packet y (c*t) ⊆ interior (Tile ι o.b) →
    (𝔼 j, peep Q (py j) y (c*t)) ≤ o.margin →
    peep Q pz (x+y) ((a+c)*t) ≤ (𝔼 j, peep Q (px j) x (a*t)) + o.e / 2 := by
  let k := o.T.δ / 2
  have hk := half_pos o.T.δ_pos
  have small (t) (ht : 0 < t) : k*t < o.T.δ * (1*t) := by
    rw [one_mul]
    exact mul_lt_mul_of_pos_right (half_lt_self o.T.δ_pos) ht
  rcases S.pass with ⟨hn, hp⟩|⟨hn, hp⟩
  · refine ⟨1, k, zero_lt_one, hk, fun x y t ht hx hy e => ?_⟩
    obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.mp hn
    have eval (f : J → ℝ) : (𝔼 i, f i) = f j := by
      rw [show f = fun _ => f j from funext (fun i => congrArg f (hj i)), Fintype.expect_const]
    rw [eval] at e
    rw [eval, add_mul]
    exact ((hp _ _ _ _ (mul_pos zero_lt_one ht) (mul_pos hk ht) (small t ht) hx hy).single j
      (e.trans (min_le_left ..))).trans (add_le_add le_rfl (by linarith [o.small, o.e_pos]))
  · refine ⟨k, 1, hk, zero_lt_one, fun x y t ht hx hy e => ?_⟩
    rw [add_comm x, add_comm k, add_mul]
    apply ((hp _ _ _ _ (mul_pos zero_lt_one ht) (mul_pos hk ht) (small t ht) hy hx).bank hn).trans
    rw [Finset.expect_add_distrib, add_comm (𝔼 _, _), add_assoc]
    apply add_le_add le_rfl
    exact le_trans (add_le_add (e.trans (min_le_right ..)) o.small) (by linarith)

omit S in
private lemma scaled {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => a*t) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul a
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ha ht

omit S [Nonempty J] in
private lemma peeps {p : J → (ι → ℝ) → ℝ} {x : ι → ℝ}
    (h : ∀ j, Clear Q (p j) x) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => 𝔼 j, peep Q (p j) x (a*t)) (𝓝[>] 0) (𝓝 (𝔼 j, p j x)) := by
  simp_rw [Finset.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun j _ => (h j).comp (scaled ha))).div_const _

lemma compare {x y}
    (hx : x ∈ interior (Tile ι b.r)) (hy : y ∈ interior (Tile ι o.b))
    (fx : ∀ j, Clear Q (px j) x) (fy : ∀ j, Clear Q (py j) y)
    (fz : Clear Q pz (x+y)) (low : (𝔼 j, py j y) < o.margin) :
    pz (x+y) ≤ (𝔼 j, px j x) + o.e / 2 := by
  obtain ⟨a, c, ha, hc, h⟩ := S.pair_peep
  refine le_of_tendsto_of_tendsto (fz.comp (scaled (add_pos ha hc)))
    ((peeps fx ha).add tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,
    Q.packet_small tendsto_const_nhds ((scaled ha).mono_right nhdsWithin_le_nhds)
      (isOpen_interior.mem_nhds hx),
    Q.packet_small tendsto_const_nhds ((scaled hc).mono_right nhdsWithin_le_nhds)
      (isOpen_interior.mem_nhds hy),
    (peeps fy hc).eventually_le_const low] with t ht hx hy e using h x y t ht hx hy e


lemma pointwise :
    ∃ y, ∀ᵐ x ∂volume, ink b.inner x - (𝔼 j, px j x) ≤
      (ink b.r (x+y) - pz (x+y)) + o.e / 2 * (ink b.r x - ink b.l x) := by
  obtain ⟨y, hy, fy, low⟩ := S.probe
  have hle : o.tip * o.b ≤ o.b := by
    nlinarith [o.b_pos, o.tip_half]
  have iy := interior_mono (Tile.mono hle) hy
  refine ⟨y, ?_⟩
  have fx : ∀ᵐ x ∂volume, ∀ j, Clear Q (px j) x :=
    ae_all_iff.mpr fun j => (S.x j).clear Q
  filter_upwards [fx, Tile.ae_interior ι b.r,
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae (S.z.clear Q)]
    with x fx interiorX fz
  have hgood := S.z.le_ink (x+y)
  have hi : 0 ≤ ink b.r x - ink b.l x := by
    rw [sub_nonneg, ink, ink]
    by_cases h : x ∈ Tile ι b.l
    · rw [indicator_of_mem h, indicator_of_mem (Tile.mono b.lr.le h)]
    · rw [indicator_of_notMem h]
      exact indicator_nonneg (fun _ _ => zero_le_one) x
  have easy := add_nonneg (sub_nonneg.mpr hgood) (mul_nonneg (half_pos o.e_pos).le hi)
  by_cases hx : x ∈ Tile ι b.inner
  · rw [ink, indicator_of_mem hx]
    by_cases hl : x ∈ Tile ι b.l
    · apply le_trans _ easy
      rw [sub_nonpos]
      exact Finset.le_expect Finset.univ_nonempty fun j _ => (S.low j x hl).ge
    · have hx' := Tile.mono b.inner_lt.le hx
      have hxy : x+y ∈ Tile ι b.r := Tile.mono
        (show b.inner + o.tip * o.b ≤ b.r by unfold Belt.inner; rw [sub_add_cancel])
        (Tile.add hx (interior_subset hy))
      rw [ink, indicator_of_mem hxy, ink, indicator_of_mem hx', ink, indicator_of_notMem hl]
      linarith [S.compare (interiorX hx') iy fx fy fz low]
  · rw [ink, indicator_of_notMem hx]
    exact le_trans (sub_nonpos.mpr (Finset.expect_nonneg fun j _ => (S.x j).nonneg x)) easy

end Surface

lemma surfaceAPI : SurfaceAPI where
  shift {ι J} _ _ _ {o b px py pz Q} S := by
    have : Nonempty ι := Fintype.card_pos_iff.mp o.pos
    obtain ⟨y, hy⟩ := S.pointwise
    let f x := ink b.r x - pz x
    have hf : Integrable f := (ink_integrable _).sub S.z.integrable
    have hf' : Integrable (fun x => f (x+y)) :=
      ((measurePreserving_add_right volume y).integrable_comp hf.aestronglyMeasurable).mpr hf
    have ink := fun t => ink_integrable (ι := ι) t
    have hg := ((ink b.r).sub (ink b.l)).const_mul (o.e / 2)
    have ht := avgIntegrable (fun j => (S.x j).integrable)
    have h := integral_mono_ae ((ink b.inner).sub ht) (hf'.add hg) hy
    simp only [Pi.sub_apply, Pi.add_apply] at h hg
    rw [integral_sub (ink _) ht, integral_ink (b.first.trans b.le_inner),
      avg_integral (fun j => (S.x j).integrable),
      integral_add hf' hg, integral_const_mul,
      integral_sub (ink b.r) (ink b.l), integral_add_right_eq_self f y] at h
    unfold f at h
    rw [integral_sub (ink _) S.z.integrable, integral_ink b.pos.le,
      integral_ink b.first] at h
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
    have := b.omitted
    unfold Belt.area at *
    linarith

/-- Delivery yields the promised gift. -/
theorem giftAPI : GiftAPI := surfaceAPI.gift

end OAI.NumberTheory.Langlands.LatticeModifications.Hum
