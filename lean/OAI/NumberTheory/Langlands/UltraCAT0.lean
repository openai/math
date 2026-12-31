module

public import OAI.NumberTheory.Langlands.XUL
public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Ultralimits of CAT(0) spaces and cones
-/

@[expose] public section

noncomputable section

open Filter Topology NNReal
namespace OAI.NumberTheory.Langlands

variable {ι : Type*} {u : Ultrafilter ι} {s : ι → ℝ≥0}
  {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] {o x y : ∀ i, X i}

namespace XUL

/-- The XUL structure for `UltraLimit`, with `o` used for the basepoint zeros (when applying
methods use `letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩`). -/
def ultra (u : Ultrafilter ι) (s : ι → ℝ≥0) (o : ∀ i, X i) :
    @XUL ι u s X _ (fun i ↦ ⟨o i⟩) (UltraLimit u s o) _ _ :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  ultraLimit u s X

variable [∀ i, Zero (X i)] {Y : Type*} [MetricSpace Y] [Zero Y]
  {L : XUL u s X Y} {p q : Y}

lemma Rep.pairing (hx : L.Rep x p) (hy : L.Rep y q) :
    Tendsto (fun i ↦ (s i : ℝ)^2 * pairing (x i) (y i)) u (𝓝 (pairing p q)) := by
  refine (((((hx.dist L.zero).pow 2).add ((hy.dist L.zero).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2).congr fun i ↦ ?_
  simp only [Langlands.pairing, Pi.zero_apply]
  ring

section
variable [∀ i, CAT0 (X i)]

lemma exists_interp (hx : L.Rep x p) (hy : L.Rep y q)
    {a : ι → ℝ} {t : ℝ} (ha : Tendsto a u (𝓝 t)) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    ∃ r, L.Rep (fun i ↦ interp (x i) (y i) (a i)) r ∧ IsComparisonPoint p q t r := by
  have hb : UltraBound u s 0 (fun i ↦ interp (x i) (y i) (a i)) := by
    refine hx.bound.trans (UltraBound.of_tendsto ((ha.mul (hx.dist hy)).congr fun i ↦ ?_))
    rw [dist_interp_left _ _ (h0 i) (h1 i)]
    ring
  obtain ⟨r, hr⟩ := L.exists_lim hb
  refine ⟨r, hr, fun b ↦ ?_⟩
  obtain ⟨z, hz⟩ := L.exists_rep b
  refine le_of_tendsto_of_tendsto ((hr.dist hz).pow _)
    ((((ha.const_sub _).mul ((hx.dist hz).pow _)).add (ha.mul ((hy.dist hz).pow _))).sub
      ((ha.mul (ha.const_sub _)).mul ((hx.dist hy).pow _))) ?_
  filter_upwards with i
  linarith [mul_le_mul_of_nonneg_left (dist_interp_sq_le (x i) (y i) (z i) (h0 i) (h1 i))
    (sq_nonneg (s i : ℝ))]

lemma cat0 (L : XUL u s X Y) : CAT0 Y where
  comparison p q _ h0 h1 := by
    obtain ⟨r, _, hr⟩ := exists_interp (L.rep_seq p) (L.rep_seq q) tendsto_const_nhds
      (fun _ ↦ h0) (fun _ ↦ h1)
    exact ⟨r, hr⟩

lemma Rep.interp (hx : L.Rep x p) (hy : L.Rep y q) {a : ι → ℝ} {t : ℝ}
    (ha : Tendsto a u (𝓝 t)) :
    L.Rep (fun i ↦ interp (x i) (y i) (a i)) (interp p q t) := by
  have h (t : ℝ) : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have := L.cat0
  obtain ⟨r, hr, hr'⟩ := exists_interp hx hy (tendsto_const_nhds.max (ha.min tendsto_const_nhds))
    (fun _ ↦ le_max_left _ _) (fun _ ↦ h _)
  simpa only [hr'.eq (le_max_left ..) (h _), interp_clamp] using hr

end

section
variable [∀ i, CAT0Cone (X i)]

lemma exists_radial (hx : L.Rep x p) {a : ι → ℝ} {t : ℝ}
    (ha : Tendsto a u (𝓝 t)) (h0 : ∀ i, 0 ≤ a i) :
    ∃ r, L.Rep (fun i ↦ dilate (a i) (x i)) r ∧ IsRadialPoint p t r := by
  have h : Tendsto (fun i ↦ s i * dist (dilate (a i) (x i)) 0) u (𝓝 (t * dist p 0)) := by
    refine (ha.mul (hx.dist L.zero)).congr fun i ↦ ?_
    rw [dist_dilate_zero _ (h0 i), Pi.zero_apply]
    ring
  have hb : UltraBound u s 0 (fun i ↦ dilate (a i) (x i)) := UltraBound.of_tendsto h
  obtain ⟨r, hr⟩ := L.exists_lim hb
  refine ⟨r, hr, tendsto_nhds_unique (hr.dist L.zero) h, tendsto_nhds_unique (hr.dist hx)
    (((ha.sub_const _).abs.mul (hx.dist L.zero)).congr fun i ↦ ?_)⟩
  rw [dist_dilate_self _ (h0 i), Pi.zero_apply]
  ring

lemma cat0Cone (L : XUL u s X Y) : CAT0Cone Y where
  toCAT0 := L.cat0
  radial p _ h0 := by
    obtain ⟨r, _, hr⟩ := exists_radial (L.rep_seq p) tendsto_const_nhds (fun _ ↦ h0)
    exact ⟨r, hr⟩
  similar p q t h0 h1 := by
    obtain ⟨x, hx⟩ := L.exists_rep p
    obtain ⟨y, hy⟩ := L.exists_rep q
    refine tendsto_nhds_unique ((L.zero.interp hx tendsto_const_nhds).dist
      (L.zero.interp hy tendsto_const_nhds)) (((hx.dist hy).const_mul _).congr fun i ↦ ?_)
    rw [Pi.zero_apply, CAT0Cone.similar _ _ _ h0 h1]
    ring

lemma Rep.dilate (hx : L.Rep x p) {a : ι → ℝ} {t : ℝ} (ha : Tendsto a u (𝓝 t)) :
    L.Rep (fun i ↦ dilate (a i) (x i)) (dilate t p) := by
  have := L.cat0Cone
  obtain ⟨r, hr, hr'⟩ := exists_radial hx (ha.max tendsto_const_nhds) (fun _ ↦ le_max_right ..)
  simpa only [hr'.eq (le_max_right ..), dilate_clamp] using hr

lemma Rep.coneAdd (hx : L.Rep x p) (hy : L.Rep y q) :
    L.Rep (fun i ↦ coneAdd (x i) (y i)) (coneAdd p q) :=
  (hx.interp hy tendsto_const_nhds).dilate tendsto_const_nhds

end
end XUL

namespace UltraLimit

instance [∀ i, CAT0 (X i)] : CAT0 (UltraLimit u s o) :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  (XUL.ultra u s o).cat0

lemma Represents.interp [∀ i, CAT0 (X i)] {p q : UltraLimit u s o}
    (hx : Represents x p) (hy : Represents y q) {a : ι → ℝ} {t : ℝ} (ha : Tendsto a u (𝓝 t)) :
    Represents (fun i ↦ interp (x i) (y i) (a i)) (interp p q t) :=
  letI : ∀ i, Zero (X i) := fun i ↦ ⟨o i⟩
  XUL.Rep.interp (L := XUL.ultra u s o) hx hy ha

variable [∀ i, Zero (X i)]

lemma Represents.pairing {p q : UltraLimit u s (0 : ∀ i, X i)}
    (hx : Represents x p) (hy : Represents y q) :
    Tendsto (fun i ↦ (s i : ℝ)^2 * pairing (x i) (y i)) u (𝓝 (pairing p q)) :=
  XUL.Rep.pairing (L := XUL.ultraLimit u s X) hx hy

variable [∀ i, CAT0Cone (X i)]

instance : CAT0Cone (UltraLimit u s (0 : ∀ i, X i)) :=
  (XUL.ultraLimit u s X).cat0Cone

lemma Represents.dilate {p : UltraLimit u s (0 : ∀ i, X i)}
    (hx : Represents x p) {a : ι → ℝ} {t : ℝ} (ha : Tendsto a u (𝓝 t)) :
    Represents (fun i ↦ dilate (a i) (x i)) (dilate t p) :=
  XUL.Rep.dilate (L := XUL.ultraLimit u s X) hx ha

lemma Represents.coneAdd {p q : UltraLimit u s (0 : ∀ i, X i)}
    (hx : Represents x p) (hy : Represents y q) :
    Represents (fun i ↦ coneAdd (x i) (y i)) (coneAdd p q) :=
  XUL.Rep.coneAdd (L := XUL.ultraLimit u s X) hx hy

end UltraLimit
end OAI.NumberTheory.Langlands
