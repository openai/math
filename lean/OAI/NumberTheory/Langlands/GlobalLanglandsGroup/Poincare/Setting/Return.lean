module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.Period
import Mathlib.Topology.UrysohnsLemma

/-!
# Separating returns in a Poincaré series

Used for the limit multiplicity input to Steinberg globalization (Papers 6 & 8).
A compactly supported function on a local factor is extended to the global
group before periodization. We can guarantee no off-diagonal returns by
restricting support at an auxiliary factor that separates rational points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open Set
open scoped Pointwise

/-- Geometry to realize correlations. Application:
`G` adelic GL of determinant norm one, `Γ` rational, `H` a product of places.
`L` another group, at an auxiliary place. -/
structure Setting (Γ G H L : Type) [Group Γ] [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L] where
  rat : Γ →* G
  discrete (S : Set G) : IsCompact S → (rat ⁻¹' S).Finite
  pr : G →ₜ* H
  inc : H →ₜ* G
  split (a) : pr (inc a) = a
  away : G →ₜ* L
  away_inc (a) : away (inc a) = 1
  detects (a) : away (rat a) = 1 → a = 1

namespace Setting

variable {Γ G H L : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L]
  (S : Setting Γ G H L)

/-- The complementary projection. -/
def rest (x : G) : G := x * (S.inc (S.pr x))⁻¹

lemma rest_one : S.rest 1 = 1 := by simp [rest]

lemma rest_inc (x a) : S.rest (x * S.inc a) = S.rest x := by
  rw [rest, rest, map_mul, S.split, map_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

lemma away_rest (x) : S.away (S.rest x) = S.away x := by
  rw [rest, map_mul, map_inv, S.away_inc, inv_one, mul_one]

/-- Extend with a fixed factor in the complementary direction. -/
def lift (b : G → ℝ) (f : H → ℂ) (x : G) : ℂ :=
  b (S.rest x) * f (S.pr x)

lemma lift_inc (b : G → ℝ) (f : H → ℂ) (x a) :
    S.lift b f (x * S.inc a) = S.lift b (fun y ↦ f (y * a)) x := by
  rw [lift, lift, S.rest_inc, map_mul, S.split]

variable {b : G → ℝ} {f : H → ℂ}

lemma lift_b {x} (hx : S.lift b f x ≠ 0) : b (S.rest x) ≠ 0 :=
  Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hx)

lemma lift_f {x} (hx : S.lift b f x ≠ 0) : f (S.pr x) ≠ 0 :=
  right_ne_zero_of_mul hx

lemma in_box {x} {B : Set G} (hb : S.rest x ∈ B) (hf : f (S.pr x) ≠ 0) :
    x ∈ B * S.inc '' tsupport f := by
  have h := mul_mem_mul hb (mem_image_of_mem S.inc (subset_tsupport f hf))
  rwa [rest, inv_mul_cancel_right] at h

variable [IsTopologicalGroup G]

lemma lift_continuous (hb : Continuous b) (hf : Continuous f) :
    Continuous (S.lift b f) := by
  have hc : Continuous S.rest :=
    continuous_id'.mul (S.inc.continuous.comp S.pr.continuous).inv
  exact (Complex.continuous_ofReal.comp (hb.comp hc)).mul (hf.comp S.pr.continuous)

lemma lift_mod (hb : HasCompactSupport b) (hf : HasCompactSupport f) :
    CompactMod (fun _ : Unit ↦ (1 : G)) (S.lift b f) := by
  refine ⟨_, hb.mul (hf.image S.inc.continuous), fun x hx ↦ ⟨(), ?_⟩⟩
  rw [one_mul]
  exact S.in_box (subset_tsupport b (S.lift_b hx)) (S.lift_f hx)

lemma lift_locFinite (hb : HasCompactSupport b) (hf : HasCompactSupport f) :
    LocFinite S.rat (S.lift b f) := by
  refine locFinite_of_compactMod (S.lift_mod hb hf) fun K hK ↦
    (S.discrete K hK).subset ?_
  rintro i ⟨_, hi⟩
  rwa [mem_preimage, ← one_mul (S.rat i)]

variable [LocallyCompactSpace G] [IsTopologicalGroup L] [T2Space L]

open Filter Topology

lemma separate (hf : HasCompactSupport f) {K : Set H} (hK : IsCompact K) :
    ∃ b : G → ℝ, Continuous b ∧ HasCompactSupport b ∧ b 1 = 1 ∧
      ∀ a ∈ K, ∀ x, S.lift b f x ≠ 0 →
        ∀ i, S.lift b f (S.rat i * x * S.inc a) ≠ 0 → i = 1 := by
  obtain ⟨B, hc, hB⟩ := exists_compact_mem_nhds (1 : G)
  let C := B * S.inc '' tsupport f
  have hC : IsCompact C := hc.mul (hf.image S.inc.continuous)
  let I := S.rat ⁻¹' (C * (S.inc '' K)⁻¹ * C⁻¹)
  have hI : I.Finite :=
    S.discrete _ ((hC.mul (hK.image S.inc.continuous).inv).mul hC.inv)
  let V := (S.away ∘ S.rat) '' (I \ {1})
  have hV : Vᶜ ∈ 𝓝 (1 : L) := by
    refine (hI.sdiff.image _).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨i, ⟨_, hi⟩, e⟩
    exact hi (S.detects _ e)
  have hd : {p : G × G | S.away p.1 * (S.away p.2)⁻¹ ∉ V} ∈ 𝓝 (1, 1) := by
    have h := ((S.away.continuous.comp continuous_fst).mul
      (S.away.continuous.comp continuous_snd).inv).tendsto (1, 1)
    change Tendsto _ _ (𝓝 (S.away 1 * (S.away 1)⁻¹)) at h
    rw [mul_inv_cancel] at h
    exact h hV
  obtain ⟨U, hU, W, hW, h⟩ := mem_nhds_prod_iff.mp hd
  have hm := mem_interior_iff_mem_nhds.mpr (inter_mem hB (inter_mem hU hW))
  obtain ⟨b, hb1, hb0, hb, _⟩ := exists_continuous_one_zero_of_isCompact
    (s := {(1 : G)}) isCompact_singleton isOpen_interior.isClosed_compl
    (disjoint_singleton_left.mpr (not_not_intro hm))
  have box (x) (hx : S.lift b f x ≠ 0) : x ∈ C ∧ S.rest x ∈ U ∩ W := by
    have : S.rest x ∈ interior (B ∩ (U ∩ W)) :=
      by_contra fun hn ↦ S.lift_b hx (hb0 hn)
    exact ⟨S.in_box (interior_subset this).1 (S.lift_f hx), (interior_subset this).2⟩
  refine ⟨b, b.continuous, hb, hb1 rfl, fun a ha x hx i hy ↦ ?_⟩
  have hi : i ∈ I := by
    have := mul_mem_mul (mul_mem_mul (box _ hy).1
      (inv_mem_inv.mpr (mem_image_of_mem S.inc ha))) (inv_mem_inv.mpr (box _ hx).1)
    rw [mul_inv_cancel_right, mul_inv_cancel_right] at this
    exact this
  by_contra hn
  have hh : S.away (S.rest (S.rat i * x * S.inc a)) * (S.away (S.rest x))⁻¹ ∉ V :=
    @h (_, _) ⟨(box _ hy).2.1, (box _ hx).2.2⟩
  rw [S.away_rest, S.away_rest, map_mul, S.away_inc, mul_one,
    map_mul, mul_inv_cancel_right] at hh
  exact hh ⟨_, ⟨hi, hn⟩, rfl⟩

end Setting
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
