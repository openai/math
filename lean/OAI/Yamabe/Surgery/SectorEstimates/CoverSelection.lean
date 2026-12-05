module

public import OAI.Yamabe.Surgery.SectorEstimates.Aggregate
public import OAI.Yamabe.Surgery.SectorEstimates.Block
import OAI.Yamabe.Surgery.SectorEstimates.FiniteCover

namespace OAI

/-!
# Selecting bins and paying for losses
-/

noncomputable section

namespace Yamabe.Surgery.SectorEstimates
open Yamabe.Manifolds Yamabe.Localization Set Filter MeasureTheory
open ToricCorner (thin)

local notation "Index" => Sector × Bool
local notation "δ" => (0.000005:ℝ)

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace X]

private structure SectorRectangle (C S R D : ℝ) (g : Riemannian BlockPoint) where
  i : Index
  w : ℝ
  y : ℝ
  wit : Witness C S R D g i w y

@[expose] public def boxImage (q : BlockPoint → X) (i : Index) (w y : ℝ) :=
  (q ∘ plot i) '' box w y

@[expose] public def BoxImageBounds (K : ℝ) (g : Riemannian X) (q : BlockPoint → X)
    (i : Index) (w y : ℝ) : Prop :=
  MeasurableSet (boxImage q i w y) ∧
    g.volumeMeasure.real (boxImage q i w y) ≤ K * (w * y) ∧
    BoxSobolev g (boxImage q i w y) (K / (w * y))

private lemma good_dichotomy {K S R D : ℝ} {g : Riemannian X} {q i w y}
    (hK : 0 ≤ K)
    (hs : Size S R D w y)
    (h : BoxImageBounds K g q i w y) :
    (BoxSobolev g (boxImage q i w y)
      (K * Real.exp (-δ * R) / Real.exp (-D*R)) ∧ 1.99 < D) ∨
    (g.volumeMeasure.real (boxImage q i w y) ≤ K * Real.exp (-δ * R) * Real.exp (-D*R) ∧ D < 2*S) := by
  rcases hs.bright_or_dark with hb | hd
  · refine Or.inl ⟨h.2.2.mono ?_, hb.2⟩
    calc
      _ ≤ K / thin R (D - δ) :=
        div_le_div_of_nonneg_left hK (Real.exp_pos _) hb.1
      _ = _ := by
        unfold thin
        rw [show -(D-δ)*R = -D*R - -δ*R by ring, Real.exp_sub]
        field_simp
  · refine Or.inr ⟨h.2.1.trans ?_, hd.2⟩
    rw [mul_assoc, ← Real.exp_add, show -δ*R + -D*R = -(D+δ)*R by ring]
    exact mul_le_mul_of_nonneg_left hd.1 hK

public lemma good_of_images [BorelSpace X] [CompactSpace X] {K S : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S) :
    ∀ᶠ R in atTop, ∀ (C D : ℝ) (g : Riemannian X) (hot : Set X) (q : BlockPoint → X),
      IsFiniteMeasure g.volumeMeasure →
      (∀ i w y, Witness C S R D (Riemannian.pull q g) i w y → BoxImageBounds K g q i w y) →
      (∀ x ∈ hot, ∃ z, q z = x ∧ SectorBounds C S R D (Riemannian.pull q g) z) →
      HasTransitionBounds g hot R D (2*S) 0.000001 := by
  classical
  filter_upwards [eventually_absorb_bins (Fintype.card (Sector × Bool) * K) S
    (show (0.000001:ℝ) < δ by norm_num), eventually_ge_atTop 0]
    with R hloss hR C D g hot q hfin hgood hhot
  let α := SectorRectangle C S R D (Riemannian.pull q g)
  have ht : thin R 0.9 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨s, hcard, hcov⟩ := select_rectangles (α := α) (mul_nonneg hS hR)
    SectorRectangle.i SectorRectangle.w SectorRectangle.y
    (fun r ↦ ⟨r.wit.width_pos, r.wit.width_small.trans ht⟩)
    (fun r ↦ ⟨by simpa [thin] using r.wit.trans_lower, r.wit.trans_upper.trans ht⟩)
  refine aggregate (s := s) (A := fun r ↦ boxImage q r.i r.w r.y)
    (fun r ↦ (hgood _ _ _ r.wit).1)
    ?_ (mul_nonneg hK (Real.exp_pos _).le) ?_
    (fun r ↦ good_dichotomy hK r.wit.toSize (hgood _ _ _ r.wit))
  · intro x hx
    obtain ⟨z,hxz,i,w,p,hzp,hp,wit⟩ := hhot x hx
    obtain ⟨r,hr,hi,hw,hy⟩ := hcov ⟨i,w,p.2.1,wit⟩
    refine ⟨r, hr, p, ⟨⟨hp.1,hp.2.trans hw⟩,hy⟩, ?_⟩
    change r.i = i at hi
    rw [Function.comp_apply, hi, hzp, hxz]
  · refine le_trans ?_ hloss
    rw [← mul_assoc, mul_right_comm _ K (2 * (S*R) + 1)]
    gcongr

end Yamabe.Surgery.SectorEstimates

end

end OAI
