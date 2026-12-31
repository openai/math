module

public import OAI.NumberTheory.Langlands.Transverse.Rank
public import OAI.NumberTheory.Langlands.Transverse.Loom.Window.FlatLoom

import OAI.NumberTheory.Langlands.OfCategoryRank
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Transverse.Proof

/-!
# The universal decomposition reads profiles

Apply MDS estimate to short slices. Unlike the proof in the text,
there is no need to form an actual limit category: a finite overlap
bound against cylinders lets us get the necessary balance directly
(with a small length mismatch that disappears after passing to
the limit in a real inequality).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac Topology
open Depths Filter

variable {B C : Ac.{0}} [Tensor B] [Abel C]
    [Depths C] [SemTensor C] [TensorRightExact C]
variable {w : Loom B C} {J : Type*} {d : ℝ}
    {ℓ : J → Length C ℝ} [∀ j, (ℓ j).DepthBounded]
    {ρ : B → ℝ} {j : J}
    (h : w.Window d ℓ) (hw : Weighting ρ)
    (size : ∀ X, (ℓ j).profile (w.F X) 0 = ρ X)
variable {X W Y : B} {f : Mor (X ⊗ₒ W) Y} {δ t : ℝ}
    {U : Sb (w.F X)}

include h hw size

theorem Projects.short (ht : 0 ≤ t)
    (pr : Projects ρ f ((ℓ j).profile U.obj t) δ)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ d) :
    ((ℓ j).sb (slice t ε U) - ε * δ) * ρ W ≤
      (ℓ j).sb (slice t ε ((w.F.map f).push (w.cyl W U))) := by
  let v := (h.short he).loom
  let L := v.F.ppLength (ℓ j)
  have ev : Eval ρ v.pp L := by
    refine ⟨v.F.ppLength_mono _, ?_⟩
    intro A _ S
    rw [← size]; exact h.short_cyl ..
  have sc : scale L = ε := by
    change (ℓ j).sb ⊤ = ε
    rw [(ℓ j).sb_top,h.short_len j he he',size,hw.unit,mul_one]
  have bal : Balanced ρ v.pp L (h.piece he t U) ((ℓ j).profile U.obj t) 0 := by
    intro A S
    rw [zero_mul,add_zero,mul_comm]
    exact h.piece_balance j he ht U S
  rw [← h.sb_piece j he,← h.sb_piece j he]
  have a := pr.image ev bal
  rw [sub_zero,sc] at a
  refine a.trans ((ℓ j).sb_mono ?_)
  change (v.F.map f).push (v.cyl W (h.piece he t U)) ≤ _
  rw [h.piece_cyl he ht]
  exact h.piece_map ..

theorem Projects.slope_pos (ht : 0 ≤ t)
    (pr : Projects ρ f ((ℓ j).profile U.obj t) δ) :
    ((ℓ j).profile U.obj t - δ) * ρ W ≤
      (ℓ j).profile ((w.F.map f).push (w.cyl W U)).obj t := by
  apply le_of_tendsto_of_tendsto
    (((slice_slope (ℓ j) ht U).sub_const δ).mul_const (ρ W)) (slice_slope (ℓ j) ht _)
  filter_upwards [Ioc_mem_nhdsGT h.pos] with ε ⟨he,he'⟩
  rw [le_div_iff₀ he, mul_right_comm, sub_mul, div_mul_cancel₀ _ he.ne', mul_comm δ]
  exact pr.short h hw size ht he he'

public theorem Projects.slope (pr : Projects ρ f ((ℓ j).profile U.obj t) δ) :
    ((ℓ j).profile U.obj t - δ) * ρ W ≤
      (ℓ j).profile ((w.F.map f).push (w.cyl W U)).obj t := by
  rcases le_total 0 t with ht|ht
  · exact pr.slope_pos h hw size ht
  rw [(ℓ j).profile_nonpos_arg _ ht] at pr
  rw [(ℓ j).profile_nonpos_arg _ ht,(ℓ j).profile_nonpos_arg _ ht]
  exact pr.slope_pos h hw size le_rfl

omit hw in
theorem upper_cyl (f : Mor (X ⊗ₒ W) Y) :
    (ℓ j).profile ((w.F.map f).push (w.cyl W U)).obj t ≤
      (ℓ j).profile U.obj t * ρ W := by
  rw [← size, ← h.profile_cyl, ← (w.cyl W U).range_incl, ← Mor.range_seq,
    (w.cyl W U).range_incl]
  exact (ℓ j).profile_epic (Mor.factor_epic _) _

attribute [local instance] finiteAPI

public theorem plan_profile [QLinear B]
    {m : ℕ} (hm : 0 < m) (hx : 0 < ρ X) {N : B}
    (hn : ρ N = charge m (ρ X)) (I : Finset (Fin m)) (t : ℝ) (U : Sb (w.F X)) :
    let p := plan X N m
    Sharp I (ρ X) ((ℓ j).profile U.obj t)
      ((ℓ j).profile ((w.F.map (p.row I)).push (w.cyl p.C U)).obj t) := by
  intro p
  let θ := (ℓ j).profile U.obj t / ρ X
  let b : ℝ := I.card / m
  have hb : ρ p.C = 1 := (plan_sizes hw hm hx hn).1
  have up {Z : B} (S : Sb (w.F Z)) : (ℓ j).profile S.obj t ≤ ρ Z :=
    ((ℓ j).profile_sub S t).trans (((ℓ j).profile_le_initial _ t).trans (size Z).le)
  have hθ : 0 ≤ θ := div_nonneg ((ℓ j).profile_nonneg _ _) hx.le
  have hθ' : θ ≤ 1 := (div_le_one hx).mpr (up U)
  have eq : ρ X * θ = (ℓ j).profile U.obj t := mul_div_cancel₀ _ hx.ne'
  apply Sharp.of_bounds hx
  constructor
  · have pr : Projects ρ (p.row I) ((ℓ j).profile U.obj t)
        (ρ X * (max (θ - b) 0 + noise m θ)) := by
      have a := FiniteAPI.projection hw X N hm
        (Subtype.val_injective (p := fun i => i ∈ I)) hθ hθ'
      rw [mul_comm θ,eq,Fintype.card_coe] at a
      exact a
    refine le_trans ?_ (pr.slope h hw size (U := U))
    rw [hb,mul_one]
    change ρ X * (min θ b - noise m θ) ≤ _
    rw [show min θ b = θ - max (θ-b) 0 by
      rcases le_total θ b with k | k
      · rw [min_eq_left k,max_eq_right (sub_nonpos.mpr k),sub_zero]
      rw [min_eq_right k,max_eq_left (sub_nonneg.mpr k),sub_sub_cancel]]
    rw [mul_sub,mul_sub,eq,mul_add,sub_sub]
  · change _ ≤ ρ X * min θ b
    rw [mul_min_of_nonneg _ _ hx.le,eq]
    refine le_min ((upper_cyl h size _).trans (by rw [hb,mul_one])) ((up _).trans ?_)
    change ρ (bipro (fun _ : I => cell X N m)) ≤ _
    change ρ (battery X N m) = 1 at hb
    rw [hw.output_mass _ _ hm,Fintype.card_coe,hb,mul_one]

end OAI.NumberTheory.Langlands.Transverse
