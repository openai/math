module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Margin
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Linear

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World

/-! Working with visible year presentations of a lattice. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Pulse Filter
open scoped Topology ENNReal

variable {I : Type} {g : Fog I}

namespace Dial

variable [Serre.Available.{0}]
variable {d : Dial g} {X : ∀ i, g.C i} {S T : ∀ i, Sb (X i)}

def photo (d : Dial g) (S : ∀ i, Sb (X i)) : BL (d.roll (g.fuse.obj X)) :=
  d.lat (g.fuse.cut S)

lemma photo_congr (d : Dial g) (e : ∀ᶠ i in g.U.f, S i = T i) :
    d.photo S = d.photo T := by
  unfold photo
  rw [g.cut_congr e]

namespace Flat

variable (hx : d.Flat (g.fuse.obj X))

include hx

lemma photo_le (h : d.Visible S) : d.photo S ≤ BL.base _ :=
  hx.lat_le (hx.valid.thick h)

lemma get_photo (h : d.Visible S) : d.get (d.photo S) = g.fuse.cut S :=
  hx.get_lat (hx.valid.thick h)

lemma photo_mono (h : d.Visible S) (hle : ∀ᶠ i in g.U.f, S i ≤ T i) :
    d.photo S ≤ d.photo T :=
  hx.lat_mono (hx.valid.thick h) (g.cut_mono hle)

/-- Limit formula for actual year price, through a visible denominator. -/
lemma photo_gap (s : d.Visible S) (t : d.Visible T) :
    Tendsto (fun i => worth g i (S i) (T i)) g.U.f (𝓝 (gap (d.photo S) (d.photo T))) := by
  have h := hx.valid.worth_limit S t
  rw [← hx.gap_lat (hx.valid.thick s) (hx.valid.thick t)] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  rw [ENNReal.toReal_ofReal (gap_nonneg ..)] at h'
  exact h'.congr (fun i => ENNReal.toReal_ofReal (worth_nonneg _ _ _ _))

lemma photo_inf (s : d.Visible S) (t : d.Visible T) :
    d.photo (fun i => S i ⊓ T i) = d.photo S ⊓ d.photo T := by
  unfold photo
  rw [g.fuse.cut_inf, hx.lat_inf (hx.valid.thick s) (hx.valid.thick t)]

lemma photo_sup (s : d.Visible S) (t : d.Visible T) :
    d.photo (fun i => S i ⊔ T i) = d.photo S ⊔ d.photo T := by
  unfold photo
  rw [g.fuse.cut_sup, hx.lat_sup (hx.valid.thick s) (hx.valid.thick t)]

lemma photo_push (s : d.Visible S) {r : ℝ} (hr : 0 ≤ r) :
    d.photo (fun i => ((d.key i r).app (X i)).push (S i)) = (d.photo S).move (-r) := by
  unfold photo
  rw [hx.valid.cut_push S hr, hx.lat_push hr (hx.valid.thick s)]

lemma photo_clip (s : d.Visible S) (t : d.Visible T) {r : ℝ} (hr : 0 ≤ r) :
    d.photo (fun i => S i ⊓ ((d.key i r).app (X i)).pull (T i)) =
    d.photo S ⊓ (d.photo T).move r := by
  unfold photo
  rw [g.fuse.cut_inf, hx.valid.cut_pull T hr, hx.lat_clip hr (hx.valid.thick s) (hx.valid.thick t)]

end Flat

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
