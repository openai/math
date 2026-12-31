module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.CAT0Sector
import Mathlib.Tactic.Module

/-!
# The single-marker foot argument

Simplification of Paper 8 u-markers T4.5 “A single marker”.
Assume the norm identity, orthogonal-pair distance equality, and
distance contraction for a point and its perpendicular foot.
Conclude the full affine pairing identity.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open scoped RealInnerProductSpace
open _root_.Filter Topology

variable {A Y : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [MetricSpace Y] [Zero Y]

public structure FootMap (Z : A → Y) : Prop where
  norm {x} : x ≠ 0 → pairing (Z x) (Z x) = 1 + 2 * ⟪x, x⟫
  foot {c x} : c ≠ 0 → ⟪c, x⟫ = ⟪c, c⟫ → 1 + 2 * ⟪c, x⟫ ≤ pairing (Z c) (Z x)
  orth {c x y} : c ≠ 0 → ⟪c, x⟫ = ⟪c, c⟫ → ⟪c, y⟫ = ⟪c, c⟫ → ⟪x, y⟫ = -1 →
    pairing (Z x) (Z y) = 1 + 2 * ⟪x, y⟫

namespace FootMap

open Langlands

variable [CAT0Cone Y] {Z : A → Y} (h : FootMap Z) {a b c x y : A}

private noncomputable def excess (Z : A → Y) (x y : A) :=
  pairing (Z x) (Z y) - (1 + 2 * ⟪x, y⟫)

omit [CAT0Cone Y] in
private lemma excess_comm (Z : A → Y) (x y : A) : excess Z x y = excess Z y x := by
  unfold excess
  rw [pairing_comm, real_inner_comm]

private lemma nz (hc : c ≠ 0) (hcx : ⟪c, x⟫ = ⟪c, c⟫) : x ≠ 0 := by
  rintro rfl
  exact (real_inner_self_pos.2 hc).ne (by simpa using hcx)

include h

/-- If a foot lies between, CAT gives excess nonnegative. In case of
equality the foot interpolates and propagates excess inequalities. -/
private lemma bracket {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (hc : c ≠ 0) (ha : ⟪c, a⟫ = ⟪c, c⟫) (hb : ⟪c, b⟫ = ⟪c, c⟫)
    (e : c = (1 - t) • a + t • b) :
    0 ≤ excess Z a b ∧ (excess Z a b = 0 →
      excess Z c a = 0 ∧ ∀ y, (1 - t) * excess Z a y + t * excess Z b y ≤ excess Z c y) := by
  have m := dist_interp_sq_le (Z a) (Z b) (Z c) ht.le hu.le
  rw [dist_sq_eq (Z a), dist_sq_eq (Z b), dist_sq_eq (Z a) (Z b),
    ← pairing_self, ← pairing_self, ← pairing_self,
    h.norm hc, h.norm (nz hc ha), h.norm (nz hc hb),
    pairing_comm (Z a) (Z c), pairing_comm (Z b) (Z c)] at m
  have pt := sub_pos.mpr hu
  have d : dist (interp (Z a) (Z b) t) (Z c) ^ 2 ≤
      2 * t * (1 - t) * excess Z a b := by
    unfold excess
    have A := h.foot hc ha
    have B := h.foot hc hb
    subst c
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm a b] at m A B
    linear_combination m + 2 * (1 - t) * A + 2 * t * B
  constructor
  · exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans d) (by positivity)
  intro e0
  rw [e0, mul_zero] at d
  have hd := dist_eq_zero.mp (sq_eq_zero_iff.mp (d.antisymm (sq_nonneg _)))
  unfold excess at *
  constructor
  · rw [← hd, pairing_interp_left _ _ ht.le hu.le, h.norm (nz hc ha), e,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm a b]
    linear_combination t * e0
  · intro y
    rw [← hd, e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination pairing_interp_ge (Z a) (Z b) (Z y) ht.le hu.le

/-- Along each spoke the excess vanishes. Also interpolate through the foot. -/
private lemma spoke (hc : c ≠ 0) (ha : ⟪c, a⟫ = ⟪c, c⟫) :
    excess Z c a = 0 ∧ ∃ (b : A) (t : ℝ), ⟪c, b⟫ = ⟪c, c⟫ ∧
      0 ≤ t ∧ t < 1 ∧ ∀ y, (1 - t) * excess Z a y + t * excess Z b y ≤ excess Z c y := by
  by_cases hca : a = c
  · subst a
    exact ⟨sub_eq_zero.mpr (h.norm hc), c, 0, rfl, le_rfl, zero_lt_one, by simp⟩
  have hd : 0 < ⟪a, a⟫ - ⟪c, c⟫ := by
    have hpos := real_inner_self_pos.2 (sub_ne_zero.mpr hca)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm c a, ha] at hpos
    simpa using hpos
  let k := (1 + ⟪c, c⟫) / (⟪a, a⟫ - ⟪c, c⟫)
  have hk : 0 < k := div_pos (by linarith only [real_inner_self_pos.2 hc]) hd
  let b := c + k • (c - a)
  have hb : ⟪c, b⟫ = ⟪c, c⟫ := by
    simp [b, inner_add_right, inner_sub_right, real_inner_smul_right, ha]
  have hab : ⟪a, b⟫ = -1 := by
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_comm c a, ha]
    linear_combination -(div_mul_cancel₀ (1 + ⟪c, c⟫) hd.ne')
  let t := 1 / (1 + k)
  have ht : 0 < t := by unfold t; positivity
  have hu : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have e : c = (1 - t) • a + t • b := by
    have et : 1 - t = t * k := by unfold t; field_simp; ring
    unfold b
    rw [smul_add, smul_smul, ← et]
    module
  obtain ⟨p, q⟩ := (h.bracket ht hu hc ha hb e).2 (sub_eq_zero.mpr (h.orth hc ha hb hab))
  exact ⟨p, b, t, hb, ht.le, hu, q⟩

/-- Excess nonnegative in a slice (affine hyperplane through z perpendicular to z)
for balanced pairs: use bracket with common foot. -/
private lemma balanced {z : A} (hz : z ≠ 0) (ha : ⟪z, a⟫ = ⟪z, z⟫)
    (hb : ⟪z, b⟫ = ⟪z, z⟫)
    (h₁ : ⟪a, b⟫ ≤ ⟪a, a⟫) (h₂ : ⟪a, b⟫ ≤ ⟪b, b⟫) :
    0 ≤ excess Z a b := by
  rcases h₁.eq_or_lt with h₁ | h₁
  · exact sub_nonneg.mpr (h.foot (nz hz ha) h₁)
  rcases h₂.eq_or_lt with h₂ | h₂
  · rw [excess_comm]
    exact sub_nonneg.mpr (h.foot (nz hz hb) ((real_inner_comm a b).trans h₂))
  let d := ⟪a, a⟫ - ⟪a, b⟫ + (⟪b, b⟫ - ⟪a, b⟫)
  have hd : 0 < d := by unfold d; linarith
  let t := (⟪a, a⟫ - ⟪a, b⟫) / d
  have ht : 0 < t := div_pos (by linarith) hd
  have hu : t < 1 := (div_lt_one hd).mpr (by unfold d; linarith)
  let c := (1 - t) • a + t • b
  have hc := nz (x := c) hz (by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ha, hb]
    ring)
  have hcab : ⟪c, a⟫ = ⟪c, b⟫ := by
    have ht' : t * d = ⟪a, a⟫ - ⟪a, b⟫ := div_mul_cancel₀ _ hd.ne'
    unfold d at ht'
    simp only [c, inner_add_left, real_inner_smul_left, real_inner_comm a b]
    linear_combination -ht'
  have hca : ⟪c, a⟫ = ⟪c, c⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hcab]; ring
  exact (h.bracket ht hu hc hca (hcab.symm.trans hca) rfl).1

variable (dim : 4 ≤ Module.finrank ℝ A)
include dim

omit h in
private lemma perp (a b c : A) (r : ℝ) (hr : 0 ≤ r) :
    ∃ v : A, ⟪a, v⟫ = 0 ∧ ⟪b, v⟫ = 0 ∧ ⟪c, v⟫ = 0 ∧ ⟪v, v⟫ = r := by
  classical
  let s : Finset A := {a, b, c}
  have hs : s.card ≤ 3 := by
    have := Finset.card_insert_le a ({b, c} : Finset A)
    have := Finset.card_insert_le b ({c} : Finset A)
    rw [Finset.card_singleton] at this
    unfold s
    omega
  let K := Submodule.span ℝ (s : Set A)
  have hk : K ≠ ⊤ := by
    intro hK
    have : Module.finrank ℝ K ≤ 3 := (finrank_span_finset_le_card s).trans hs
    rw [hK, finrank_top] at this
    omega
  let : Nontrivial Kᗮ := Submodule.nontrivial_iff_ne_bot.mpr
    (Submodule.orthogonal_eq_bot_iff.not.mpr hk)
  obtain ⟨⟨v, hv⟩,hv'⟩ := exists_norm_eq Kᗮ (Real.sqrt_nonneg r)
  have g (x : A) (hx : x ∈ s) : ⟪x, v⟫ = 0 := hv x (Submodule.subset_span hx)
  refine ⟨v, g _ (by simp [s]),g _ (by simp [s]),g _ (by simp [s]),?_⟩
  change ‖v‖ = _ at hv'
  rw [real_inner_self_eq_norm_sq, hv', Real.sq_sqrt hr]

/-- Grow norms within a slice until balanced; excess inequality propagates back. -/
private lemma grow {z : A} (hz : z ≠ 0) (ha : ⟪z, a⟫ = ⟪z, z⟫)
    (hb : ⟪z, b⟫ = ⟪z, z⟫) (h₂ : ⟪a, b⟫ ≤ ⟪b, b⟫)
    (n : ℕ) (hn : ⟪a, b⟫ ≤ ⟪a, a⟫ + n) : 0 ≤ excess Z a b := by
  induction n generalizing a with
  | zero => exact h.balanced hz ha hb (by simpa using hn) h₂
  | succ n ih =>
    have ha0 := nz hz ha
    have pos := (real_inner_self_pos.2 ha0).le
    obtain ⟨v, hav, hbv, hzv, hv⟩ := perp dim a b z (1 + ⟪a, a⟫) (by linarith)
    have step (w : A) (haw : ⟪a, w⟫ = 0) (hbw : ⟪b, w⟫ = 0) (hzw : ⟪z, w⟫ = 0)
        (hw : ⟪w, w⟫ = 1 + ⟪a, a⟫) :
        ⟪a, a + w⟫ = ⟪a, a⟫ ∧ 0 ≤ excess Z (a + w) b := by
      constructor
      · rw [inner_add_right, haw, add_zero]
      apply ih
      · rw [inner_add_right, hzw, add_zero, ha]
      · rwa [inner_add_left, real_inner_comm b w, hbw, add_zero]
      · simp only [inner_add_left, inner_add_right, real_inner_comm b w,
          real_inner_comm a w, haw, hbw, hw]
        push_cast at hn
        linarith only [hn, pos]
    obtain ⟨hx, hx'⟩ := step v hav hbv hzv hv
    obtain ⟨hy, hy'⟩ := step (-v) (by simp [hav]) (by simp [hbv]) (by simp [hzv]) (by simpa using hv)
    have q := (h.bracket (t := 1/2) (by norm_num) (by norm_num) ha0 hx hy (by module)).2
    have eq := h.orth ha0 hx hy (by
      simp only [inner_add_right, inner_add_left, inner_neg_right, hv, real_inner_comm a v, hav]
      ring)
    have q' := (q (sub_eq_zero.mpr eq)).2 b
    linarith only [hx', hy', q']

private lemma nonneg {z : A} (hz : z ≠ 0) (ha : ⟪z, a⟫ = ⟪z, z⟫)
    (hb : ⟪z, b⟫ = ⟪z, z⟫) : 0 ≤ excess Z a b := by
  have ab := real_inner_self_nonneg (x := a-b)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a b] at ab
  obtain ⟨n, hn⟩ := exists_nat_gt ⟪a, b⟫
  rcases le_total ⟪a, a⟫ ⟪b, b⟫ with ea|eb
  · apply h.grow dim hz ha hb (by linarith only [ea, ab]) n
    linarith only [hn, real_inner_self_nonneg (x := a)]
  · rw [excess_comm]
    apply h.grow dim hz hb ha _ n
    · rw [real_inner_comm]
      linarith only [hn, real_inner_self_nonneg (x := b)]
    · rw [real_inner_comm a b]
      linarith only [eb, ab]

/-- All excesses in a slice vanish by spoke propagation. -/
private lemma on_slice {z : A} (hz : z ≠ 0) (ha : ⟪z, a⟫ = ⟪z, z⟫)
    (hb : ⟪z, b⟫ = ⟪z, z⟫) : excess Z a b = 0 := by
  obtain ⟨c, t, hc, ht, hu, hi⟩ := (h.spoke hz ha).2
  apply le_antisymm _ (h.nonneg dim hz ha hb)
  specialize hi b
  rw [(h.spoke hz hb).1] at hi
  by_contra! hp
  exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu) hp)
    (mul_nonneg ht (h.nonneg dim hz hc hb))).not_ge hi

omit dim in
private lemma continuity (ha : a ≠ 0) (hab : ⟪a, b⟫ = 0) :
    Tendsto (fun t : ℝ => Z (a + t • b)) (𝓝[>] 0) (𝓝 (Z a)) := by
  have sq (t : ℝ) : dist (Z (a + t • b)) (Z a) ^ 2 = 2 * t ^ 2 * ⟪b, b⟫ := by
    have ht : ⟪a, a + t • b⟫ = ⟪a, a⟫ := by simp [inner_add_right, real_inner_smul_right, hab]
    rw [dist_sq_eq, ← pairing_self, ← pairing_self, h.norm ha, h.norm (nz ha ht),
      pairing_comm, sub_eq_zero.mp (h.spoke ha ht).1]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b, hab]
    ring
  rw [tendsto_iff_dist_tendsto_zero]
  have v : Tendsto (fun t : ℝ => dist (Z (a + t • b)) (Z a) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [sq]
    simpa using ((show Continuous (fun t : ℝ => 2 * t ^ 2 * ⟪b, b⟫) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi _))
  simpa [Real.sqrt_sq dist_nonneg] using v.sqrt

/-- Foot rigidity: the full affine pairing identity. -/
public theorem pairing_eq (ha : a ≠ 0) (hb : b ≠ 0) :
    pairing (Z a) (Z b) = 1 + 2 * ⟪a, b⟫ := by
  obtain ⟨c, ac, bc, _,cc⟩ := perp dim a b 0 1 zero_le_one
  have hc : c ≠ 0 := real_inner_self_pos.mp (by rw [cc]; norm_num)
  let f (t : ℝ) := 1 + 2 * ⟪a + t • c, b + t • c⟫
  have vf : Tendsto f (𝓝[>] 0) (𝓝 (1 + 2 * ⟪a, b⟫)) := by
    have hf : Continuous f := by unfold f; fun_prop
    simpa [f] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.continuity ha ac).pairing (h.continuity hb bc)) vf ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  apply sub_eq_zero.mp
  apply h.on_slice dim (smul_ne_zero ht.ne' hc)
  · rw [inner_add_right, real_inner_smul_left, real_inner_comm a c, ac, mul_zero, zero_add]
  · rw [inner_add_right, real_inner_smul_left, real_inner_comm b c, bc, mul_zero, zero_add]

end FootMap

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
