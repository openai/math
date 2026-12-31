module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Width avenues

Two slots with hub margin; the XP aperture in either lane is open at
the top and computed with the hub margin removed. This gives the room
for the sweep. Non-hub colors can have zero width.

`Avenue H wide p q` presents a whole face and wide predicate as a pair
of unilateral bays. In particular presents the sides of `Strait`
in either order, without changing its predicate.

`Aim wide p a x b` selects a bay for XP with slope `a`. Here `b`
is the fee, `x` is the total width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Tide

variable {H F G : Face}

/-- Slot of a bay. -/
abbrev lane (p : Bay F) : Finset ℕ := {p.hub.1}

structure Avenue (H : Face) (wide : Qty → Prop) (p : Bay F) (q : Bay G) : Prop where
  run : p.Sound
  side : q.Sound
  apart : Disjoint (lane p) (lane q)
  face : H = F ∪ G
  lanes : H.slots = lane p ∪ lane q
  fx : H.onSlots (lane p) = F
  fy : H.onSlots (lane q) = G
  space {x} : wide x ↔ H.White x ∧ p.bound < x p.hub ∧ q.bound < x q.hub

structure Aim (wide : Qty → Prop) (p : Bay F) (a : ℚ) (x : Qty) (b : ℚ) : Prop where
  wide : wide x
  nonneg : 0 ≤ b
  lt : b < (XP.cap F a x : ℝ) - a * p.bound

variable {p : Bay F} {q : Bay G} {wide : Qty → Prop} {x y : Qty} {a b c : ℚ}

theorem strait_avenue {t : Stereo.Twin} {σ : Strait t} (h : σ.Sound) :
    Avenue t.face σ.Wide σ.left σ.right where
  run := ⟨h.left,h.good.left,h.nonneg⟩
  side := ⟨h.right,h.good.right,h.nonneg⟩
  apart := by simpa [lane, Strait.left, Strait.right] using h.good.ne
  face := rfl
  lanes := h.good.slots.trans (Finset.singleton_union ..).symm
  fx := h.good.fx
  fy := h.good.fy
  space := Iff.rfl

namespace Avenue

variable (h : Avenue H wide p q)
include h

theorem symm : Avenue H wide q p where
  run := h.side
  side := h.run
  apart := h.apart.symm
  face := h.face.trans (Finset.union_comm ..)
  lanes := h.lanes.trans (Finset.union_comm ..)
  fx := h.fy
  fy := h.fx
  space := h.space.trans (and_congr_right' and_comm)


theorem white (w : wide x) : H.White x :=
  (h.space.mp w).1

theorem bisects {I : Type} (s : Station I) (e : s.F = H) : Bisects s (lane p) (lane q) :=
  ⟨h.apart, by rw [e,h.lanes]⟩

theorem subset : F ⊆ H := by
  rw [h.face]; exact Finset.subset_union_left

theorem mono (w : wide x) (l : x ≤ y) (s : H.supports y) : wide y := by
  obtain ⟨wx,b,d⟩ := h.space.mp w
  refine h.space.mpr ⟨⟨s,wx.nonneg.trans l,fun r hr => ?_⟩,
    b.trans_le (Rat.cast_le.mpr (l _)),d.trans_le (Rat.cast_le.mpr (l _))⟩
  obtain ⟨k,e⟩ := wx.positive r hr
  exact ⟨_, e.trans_le (l _)⟩

theorem add (w : wide x) (s : H.supports y) (n : 0 ≤ y) : wide (x + y) :=
  h.mono w (fun _ => le_add_of_nonneg_right (n _)) ((h.white w).supports.add s)

theorem project (w : wide x) : p.Wide (x.onSlots (lane p)) :=
  ⟨by have e := Slots.white (h.white w) (lane p); rwa [h.fx] at e, by simpa [Qty.onSlots,lane] using (h.space.mp w).2.1⟩

theorem self_proj (s : F.supports x) : x.onSlots (lane p) = x :=
  Slots.self (h.fx.symm ▸ s)

theorem zero_proj (s : G.supports y) : y.onSlots (lane p) = 0 :=
  Slots.zero (h.fy.symm ▸ s) h.apart.symm


theorem sum_proj (sx : F.supports x) (sy : G.supports y) :
    Qty.onSlots (x+y) (lane p) = x := by
  rw [Slots.add, h.self_proj sx, h.zero_proj sy, add_zero]

theorem recombine (sx : H.supports x) :
    x.onSlots (lane p) + x.onSlots (lane q) = x := by
  funext c
  by_cases m : c ∈ H
  · have s : c.1 ∈ H.slots := Finset.mem_image_of_mem _ m
    rw [h.lanes, Finset.mem_union] at s
    rcases s with l|r
    · simp [Qty.onSlots,l,Finset.disjoint_left.mp h.apart l]
    · simp [Qty.onSlots,r,Finset.disjoint_right.mp h.apart r]
  · simp [Qty.onSlots,sx c m]

theorem mk_Wide (sup : H.supports x) (nn : 0 ≤ x)
    (wx : p.bound < x p.hub) (wy : q.bound < x q.hub) : wide x := by
  refine h.space.mpr ⟨⟨sup,nn,?_⟩,wx,wy⟩
  rw [h.lanes]
  intro r s
  rcases Finset.mem_union.mp s with l|r'
  · rw [Finset.mem_singleton.mp l]
    exact ⟨p.hub.2,Rat.cast_pos.mp (h.run.nonneg.trans_lt wx)⟩
  · rw [Finset.mem_singleton.mp r']
    exact ⟨q.hub.2,Rat.cast_pos.mp (h.side.nonneg.trans_lt wy)⟩

theorem sum (wx : p.Wide x) (wy : q.Wide y) : wide (x+y) :=
  h.mk_Wide ((wx.1.supports.mono h.subset).add (wy.1.supports.mono h.symm.subset))
    (fun _ => add_nonneg (wx.1.nonneg _) (wy.1.nonneg _))
    (wx.2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_right (wy.1.nonneg _))))
    (wy.2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_left (wx.1.nonneg _))))

end Avenue

theorem bay_wide (h : p.Sound) (sup : F.supports x) (nn : 0 ≤ x)
    (w : p.bound < x p.hub) : p.Wide x := by
  refine ⟨⟨sup,nn,?_⟩,w⟩
  rw [h.slots]
  intro r m
  rw [Finset.mem_singleton.mp m]
  exact ⟨_,Rat.cast_pos.mp (h.nonneg.trans_lt w)⟩

theorem bay_mono (h : p.Sound) (wx : p.Wide x) (l : x ≤ y) (s : F.supports y) :
    p.Wide y :=
  bay_wide h s (wx.1.nonneg.trans l) (wx.2.trans_le (Rat.cast_le.mpr (l _)))

theorem bay_add (h : p.Sound) (wx : p.Wide x) (s : F.supports y) (nn : 0 ≤ y) :
    p.Wide (x+y) :=
  bay_mono h wx (fun _ => le_add_of_nonneg_right (nn _)) (wx.1.supports.add s)

lemma lane_cap (h : p.Sound) (x : Qty) (a : ℚ) :
    XP.cap F a (x.onSlots (lane p)) = XP.cap F a x := by
  refine congrArg ((a * ·)) (Finset.sum_congr rfl (fun c m => ?_))
  have mem : c.1 ∈ F.slots := Finset.mem_image_of_mem _ m
  rw [h.slots] at mem
  exact ite_eq_left mem


namespace Aim

lemma project (h : Aim wide p a x b) (pair : Avenue H wide p q) :
    Aim p.Wide p a (x.onSlots (lane p)) b where
  wide := pair.project h.wide
  nonneg := h.nonneg
  lt := by rw [lane_cap pair.run]; exact h.lt

lemma lower (h : Aim wide p a x b) (nn : 0 ≤ c) (le : c ≤ b) :
    Aim wide p a x c :=
  ⟨h.wide,nn,(Rat.cast_le.mpr le).trans_lt h.lt⟩

lemma advance (h : Aim wide p a x b) (wy : wide (x+y))
    (nn : 0 ≤ c) (le : c ≤ XP.cap F a y) :
    Aim wide p a (x+y) (b+c) := by
  refine ⟨wy,add_nonneg h.nonneg nn,?_⟩
  have eq : XP.cap F a (x+y) = XP.cap F a x + XP.cap F a y := by
    simp [XP.cap, Finset.sum_add_distrib, mul_add]
  rw [eq, Rat.cast_add, Rat.cast_add, add_sub_right_comm]
  exact add_lt_add_of_lt_of_le h.lt (Rat.cast_le.mpr le)

lemma live (h : Aim p.Wide p a x b) (sound : p.Sound) (pos : 0 < a) :
    XP.Live F a x b :=
  ⟨h.wide.1,h.nonneg,Rat.cast_le.mp (h.lt.le.trans
    (sub_le_self _ (mul_nonneg (Rat.cast_nonneg.mpr pos.le) sound.nonneg)))⟩

lemma free (wx : wide x) (sound : p.Sound) (pos : 0 < a)
    (wn : 0 ≤ x) (m : p.bound < x p.hub) : Aim wide p a x 0 := by
  refine ⟨wx,le_rfl,?_⟩
  rw [XP.cap,Rat.cast_zero, sub_pos, Rat.cast_mul]
  exact mul_lt_mul_of_pos_left (m.trans_le <| Rat.cast_le.mpr
    (Finset.single_le_sum (fun i _ => wn i) sound.mem)) (Rat.cast_pos.mpr pos)

end Aim

namespace Avenue

variable (h : Avenue H wide p q)
include h

lemma zero (wx : wide x) (pos : 0 < a) : Aim wide p a x 0 :=
  Aim.free wx h.run pos (h.white wx).nonneg (h.space.mp wx).2.1

lemma aim_sum (wx : Aim p.Wide p a x b) (wy : q.Wide y) :
    Aim wide p a (x+y) b where
  wide := h.sum wx.wide wy
  nonneg := wx.nonneg
  lt := by
    rw [← lane_cap h.run, h.sum_proj wx.wide.1.supports wy.1.supports]
    exact wx.lt

lemma advance (wx : Aim wide p a x b) (wy : XP.Live F a y c) :
    Aim wide p a (x+y) (b+c) :=
  wx.advance (h.add wx.wide (wy.white.supports.mono h.subset) wy.white.nonneg) wy.nonneg wy.le

lemma keep (wx : Aim wide p a x b) (s : G.supports y) (nn : 0 ≤ y) :
    Aim wide p a (x+y) b := by
  rw [← add_zero b]
  apply wx.advance (h.add wx.wide (s.mono h.symm.subset) nn) le_rfl
  rw [← lane_cap h.run, h.zero_proj s]
  simp [XP.cap]

end Avenue

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
