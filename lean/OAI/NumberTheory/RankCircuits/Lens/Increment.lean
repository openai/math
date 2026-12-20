/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.HSlice

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

open Tally RateGrid

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {s : Slot}

namespace RadialView
variable {X : C.Obj}

/-- High (length) primitive. -/
def lenUp (P : RadialView X) (U : X.Sub) (x : ℝˢ) : G.R :=
  ((P x).image U).dim

/-- Low (horizontal) primitive. -/
def hlUp (P : RadialView X) (s : Slot) (U : X.Sub) (x : ℝˢ) : G.R :=
  P.hl s ((P x).image U)

/-- Increment subobject. -/
def gain (P : RadialView X) (U : X.Sub) (x y : ℝˢ) : X.Sub :=
  (P y).image (U ⊓ (P x).ker)

@[legal] theorem legal_lenUp : Legal (@lenUp G _ C) := by unfold lenUp; legal
@[legal] theorem legal_hlUp : Legal (@hlUp G _ C) := by unfold hlUp; legal
@[legal] theorem legal_gain : Legal (@gain G _ C) := by unfold gain; legal

theorem gain_le (P : RadialView X) (U : X.Sub) (x y : ℝˢ) : P.gain U x y ≤ (P.slice x y).image U := by
  intro i z h
  obtain ⟨z,hz,rfl⟩ := Hom.mem_image.mp h
  obtain ⟨u,k⟩ := Obj.Sub.mem_inf.mp hz
  exact Hom.mem_image.mpr ⟨z,u,by simp [slice,Hom.mem_ker.mp k]⟩


theorem gain_range (P : RadialView X) (U : X.Sub) (x y : ℝˢ) :
    P.gain U x y ≤ (P.slice x y).range :=
  (P.gain_le ..).trans (Hom.image_le_range ..)

namespace On
variable {P : RadialView X} {a b x y : ℝˢ} (p : P.On a b) (U : X.Sub)
include p

theorem le_gain (e : x ≤ y) : U ⊓ (P.slice x y).range ≤ P.gain U x y := by
  rw [p.range_slice e]
  intro i z h
  obtain ⟨u,k⟩ := Obj.Sub.mem_inf.mp h
  obtain ⟨kx,r⟩ := Obj.Sub.mem_inf.mp k
  exact Hom.mem_image.mpr ⟨z,Obj.Sub.mem_inf.mpr ⟨u,kx⟩,(p.proj _).mem_range.mp r⟩

theorem len_increment (e : x ≤ y) :
    P.lenUp U y - P.lenUp U x = (P.gain U x y).dim := by
  have h := (P y).dim_inf_ker_add_image (U ⊓ (P x).ker)
  rw [inf_assoc,inf_eq_right.mpr (p.ker_anti e)] at h
  rw [lenUp,lenUp,gain]
  cash [(P x).dim_inf_ker_add_image U,(P y).dim_inf_ker_add_image U]

theorem lenUp_mono : Monotone (P.lenUp U) := by
  intro x y e
  rw [← sub_nonneg,p.len_increment U e]
  exact Obj.Sub.dim_nonneg _


theorem len_restrict (e : x ≤ y) (t : ℝˢ) :
    ((P t).image ((P y).image U)).dim - ((P t).image ((P x).image U)).dim =
      ((P t).image (P.gain U x y)).dim := by
  rw [gain,← Hom.image_comp,← Hom.image_comp,← Hom.image_comp,p.comp,p.comp]
  rcases le_total x t with d|d
  · rw [min_eq_right d]
    exact p.len_increment U (le_min d e)
  · rw [min_eq_left d, min_eq_left (d.trans e), sub_self]
    have h : (P t).image (U ⊓ (P x).ker) = ⊥ := by
      apply bot_unique; rw [Hom.image_le,Hom.preimage_bot]
      exact inf_le_right.trans (p.ker_anti d)
    rw [h,Obj.Sub.dim_bot]

theorem hl_increment (e : x ≤ y) (s : Slot) :
    P.hlUp s U y - P.hlUp s U x = P.hl s (P.gain U x y) := by
  have lp : Legal P := p.legal
  unfold hlUp hl
  focus_sum
  intro
  rw [← mul_sub,p.len_restrict U e]

private theorem ends : (P a).image U = ⊥ ∧ (P b).image U = U := by
  rw [p.left,p.right]
  constructor
  · apply bot_unique
    intro i x h
    obtain ⟨y,_,rfl⟩ := Hom.mem_image.mp h
    simp
  · ext; simp [hx_mem]

theorem lenUp_full : P.lenUp U b - P.lenUp U a = U.dim := by
  rw [lenUp,lenUp,(p.ends U).1,(p.ends U).2,Obj.Sub.dim_bot,sub_zero]

omit p


theorem hlUp_mono (p : P.On s.a s.b) (U : X.Sub) : Monotone (P.hlUp s U) := by
  intro x y e
  rw [← sub_nonneg,p.hl_increment U e]
  exact p.hl_nonneg _

theorem hlUp_full (p : P.On s.a s.b) (U : X.Sub) :
    P.hlUp s U s.b - P.hlUp s U s.a = P.hl s U := by
  rw [hlUp,hlUp,(p.ends U).1,(p.ends U).2,p.hl_bot,sub_zero]

end On
end RadialView
end OAI.NumberTheory.RankCircuits.Square
