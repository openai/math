module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Window
public import OAI.AlgebraicGeometry.Langlands.Berk.BoxCurve

import OAI.AlgebraicGeometry.Langlands.Berk.FinitePush
import OAI.NumberTheory.Langlands.BLine.Limits

/-! Compact test per coordinate, allowing a finite surjective curve cover. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands

open Berk Set

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K]

local notation "D" => TateAlg Unit K
local notation "X" => TateAlg.X (A := K) ()

private theorem disk_upper (M : ℝ) {a b : ℝ} (h : a < b)
    {r : K} (hr : 0 < ‖r‖) (hr' : ‖r‖ < 1) :
    ∃ C : Set K, IsCompact C ∧ (∀ y ∈ C, ‖y‖ ≤ ‖r‖) ∧
      ∀ v : (D →ₐ[K] K) → ℝ, WPSHOn (inner K D) v → (∀ x, v x ≤ M) →
        (∀ x, x X ∈ C → v x ≤ a) → ∀ x, ‖x X‖ ≤ ‖r‖ → v x ≤ b := by
  obtain ⟨s,hs,hs'⟩ := BLine.exists_norm_between K hr.le hr'
  let d : BLine.Disk K := ⟨0,‖r‖,hr,r,rfl⟩
  let e : BLine.Disk K := ⟨0,‖s‖,hr.trans hs,s,rfl⟩
  let u := unitDisk K
  have sub : d.box.set ⊆ interior e.box.set := by
    simp only [BLine.Disk.box_set]
    exact fun _ hx => interior_maximal e.opened_subset_closed e.isOpen_opened
      (lt_of_le_of_lt hx hs)
  have sub' : e.box.set ⊆ interior u.box.set := by
    simp only [BLine.Disk.box_set]
    exact fun _ hx => interior_maximal u.opened_subset_closed u.isOpen_opened
      (lt_of_le_of_lt hx hs')
  have sub'' := sub.trans (interior_subset.trans (sub'.trans interior_subset))
  obtain ⟨c,hac,hcb⟩ := exists_between h
  obtain ⟨C,hC,hd,ht⟩ := BLine.Box.compact_test (U := univ) sub
    (fun _ _ => Filter.univ_mem) hcb M
  have eq (y) : BLine.pt y ∈ d.box.set ↔ ‖y‖ ≤ ‖r‖ := by
    rw [BLine.Disk.box_set]
    change dist y 0 ≤ _ ↔ _
    rw [dist_zero_right]
  refine ⟨C,hC,fun y hy => (eq _).mp (hd hy).2,?_⟩
  intro v hw hm hc x hx
  have Dm := tate_model K
  have hx' := (eq _).mpr hx
  have hx'' : Dm.point (x X) = x := Dm.coord_injective (Dm.point_apply (sub'' hx'))
  have w : BLine.WPSHOn e.box.set (v ∘ Dm.point) := fun _ hx => Dm.wpsh hw _ (sub' hx)
  have wx := w _ (interior_subset (sub hx'))
  rw [← show (v ∘ Dm.point) (x X) = v x from congrArg _ hx'', ← wx.extend_pt]
  exact ht _ w (fun _ _ => hm _) (fun y hy => (hc _
    (by rw [Dm.point_apply (sub'' (hd hy).2)]; exact hy)).trans_lt hac) _ hx'

/-- Lower-bound trap in the disk of radius |r|. -/
theorem disk_trap (M : ℝ) {a b : ℝ} (h : a < b)
    {r : K} (hr : 0 < ‖r‖) (hr' : ‖r‖ < 1) :
    ∃ C : Set K, IsCompact C ∧ (∀ y ∈ C, ‖y‖ ≤ ‖r‖) ∧
      ∀ {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
        [CompleteSpace A] [Affinoid K A]
        (f : D →ₐ[K] A) (_ : f.Finite) (_ : Function.Injective f)
        (v : (A →ₐ[K] K) → ℝ),
        WPSHOn (inner K A) (-v) → (∀ x, M ≤ v x) →
        (∀ x, x (f X) ∈ C → b ≤ v x) → ∀ x, ‖x (f X)‖ ≤ ‖r‖ → a ≤ v x := by
  obtain ⟨C,hc,hs,ht⟩ := disk_upper (-M) (neg_lt_neg h) hr hr'
  refine ⟨C,hc,hs,?_⟩
  intro A _ _ _ _ _ f hf hi v hw hm hc x hx
  have bound (z : D →ₐ[K] K) (m : ℝ) (hh : ∀ y, y.comp f = z → m ≤ v y) :
      push f (-v) z ≤ -m := by
    obtain ⟨y,hy⟩ := (fullFibers_finite f hf hi).surj (pt z)
    obtain ⟨w,rfl⟩ := pt_of_map_finite f hf hy
    have he : w.comp f = z := pt_injective hy
    refine csSup_le ⟨_,w,he,rfl⟩ ?_
    rintro _ ⟨y,hy,rfl⟩
    exact neg_le_neg (hh y hy)
  have hpush : push f (-v) (x.comp f) ≤ -a :=
    ht _ (hw.push_finite f hf hi (tate_model K).covered_inner)
      (fun z => bound z M (fun y _ => hm y))
      (fun z hz => bound z b (fun y hy => hc y (by subst z; exact hz))) _ hx
  apply neg_le_neg_iff.mp
  refine le_trans ?_ hpush
  refine le_csSup ⟨-M,?_⟩ ⟨x,rfl,rfl⟩
  rintro _ ⟨y,hy,rfl⟩
  exact neg_le_neg (hm y)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
