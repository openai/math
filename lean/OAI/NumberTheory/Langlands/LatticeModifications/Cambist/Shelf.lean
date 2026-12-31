module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Spectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Royalty
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Margin

/-!
# Annual rotation shelf in the booster
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open Mandate Supply PIT Cuisine Tide Stereo Filter

section
variable {t : Twin} {s : Strait t} {a : ℚ} {b : Bool} {x : Qty} {z : ℚ}

lemma aim_spare {F : Face} {p : Bay F} (hp : p.Sound)
    (ha : 0 < a) (h : Aim p.Wide p a x z) (r : ℚ) (hr : (r : ℝ) ≤ p.bound) :
    Spare F a (x - Pi.single p.hub r) z := by
  refine ⟨(h.after hp ha hr).white,h.nonneg,?_⟩
  change z < XP.cap F a (x - deposit p r)
  rw [cap_remains hp]
  apply Rat.cast_lt (K := ℝ) |>.mp
  rw [Rat.cast_sub,Rat.cast_mul]
  exact h.lt.trans_le (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hr (Rat.cast_nonneg.mpr ha.le)) _)

lemma aim_spare_gross {F : Face} {p : Bay F} (hp : p.Sound)
    (ha : 0 < a) (h : Aim p.Wide p a x z) : Spare F a x z := by
  simpa using aim_spare hp ha h 0 (by simpa using hp.nonneg)

/-- Width projected to one side. -/
abbrev part (t : Twin) (b : Bool) (x : Qty) := x.onSlots (slots t b)

/-- Billing on side `c` of pose with charged side `b`. -/
def yaw (b : Bool) (z : ℚ) (c : Bool) : ℚ := if b = c then z else 0

lemma lease_part (hs : s.Sound) (ha : 0 < a) (h : lease s a b x z) (c : Bool) :
    Aim (bay s c).Wide (bay s c) a (part t c x) (yaw b z c) := by
  have av := avenue hs c
  rw [part, ← lane_bay s c, yaw]
  split
  · rename_i e
    subst b
    exact h.project av
  · exact (av.zero h.wide ha).project av

lemma spare_part (hs : s.Sound) (ha : 0 < a) (h : lease s a b x z) (c : Bool) :
    Spare (side t c) a (part t c x) (yaw b z c) :=
  aim_spare_gross (avenue hs c).run ha (lease_part hs ha h c)

end


variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p}

variable {y : ℕ → S.QuakeShape} {P : Site l y}

abbrev twin (P : Site l y) : Twin := ⟨P.s.x,P.s.y,P.X,P.Y⟩

/-- Strait at the literal hub columns with the given threshold. -/
abbrev strait (P : Site l y) (r : ℝ) : Strait (twin P) :=
  ⟨P.i.val.2,P.j.val.2,r⟩

/-- Overhead rate carried by `L`, affordable.
`r` denotes the strait *threshold* (so already includes aperture factor). -/
structure Shelf (L : Layout P) (j : ℚ) (r : ℝ) : Prop where
  pos : 0 < j
  good : P.Good
  fee : ∃ g : ℚ, L.Reserve g ∧ (g : ℝ) * j ≤ r

variable {L : Layout P} {j : ℚ} {r : ℝ}

lemma shelf (h : P.Good) (hj : 0 < j) {g : ℝ} (hc : P.Clear g) (hr : g * j ≤ r) :
    ∃ L : Layout P, Shelf L j r := by
  obtain ⟨g',hlt,hc'⟩ := hc.excess
  obtain ⟨L,hL⟩ := Layout.reserve h hc'
  exact ⟨L,hj,h,g',hL,
    (mul_le_mul_of_nonneg_right hlt.le (Rat.cast_nonneg.mpr hj.le)).trans hr⟩

/-- Overhead widths in the layout. -/
def overhead (L : Layout P) (j : ℚ) : Bool → Qty
  | false => ((L.C + 1) * j) • P.X.extend L.hx
  | true => ((L.C + 1) * j) • P.Y.extend L.hy

namespace Shelf
variable (h : Shelf L j r)
include h

lemma weak : L.Weak := h.fee.choose_spec.1.toWeak

lemma rate_pos : 0 < r := by
  obtain ⟨g,hg,hr⟩ := h.fee
  exact (mul_pos (Rat.cast_pos.mpr hg.rate) (Rat.cast_pos.mpr h.pos)).trans_le hr

lemma twin_good : (twin P).Good :=
  ⟨h.good.sane.diff,h.good.left,h.good.right⟩

lemma left : ((strait P r).left.hub : Col) = P.i :=
  Prod.ext (h.good.slot_x P.i.property).symm rfl

lemma right : ((strait P r).right.hub : Col) = P.j :=
  Prod.ext (h.good.slot_y P.j.property).symm rfl

lemma sound : (strait P r).Sound := by
  refine ⟨h.twin_good,?_,?_,h.rate_pos.le⟩
  · change (strait P r).left.hub ∈ _
    rw [h.left]
    exact P.i.property
  · change (strait P r).right.hub ∈ _
    rw [h.right]
    exact P.j.property

lemma overhead_eq (b : Bool) :
    ∃ c : ℚ, (c : ℝ) ≤ (bay (strait P r) b).bound ∧
      overhead L j b = Pi.single (bay (strait P r) b).hub c := by
  obtain ⟨g,hg,hr⟩ := h.fee
  refine ⟨g*j,?_,?_⟩
  · rw [Rat.cast_mul]
    cases b <;> exact hr
  cases b
  · rw [overhead, hg.ext_x, ← h.left]; rfl
  · rw [overhead, hg.ext_y, ← h.right]; rfl

variable {x : Qty} {a z : ℚ} {b : Bool}

lemma spare_after (ha : 0 < a) (hx : lease (strait P r) a b x z) (c : Bool) :
    Spare (side (twin P) c) a (part (twin P) c x - overhead L j c) (yaw b z c) := by
  obtain ⟨u,hu,e⟩ := h.overhead_eq c
  rw [e]
  exact aim_spare (avenue h.sound c).run ha (lease_part h.sound ha hx c) u hu

end Shelf

variable {x : Qty} {a z : ℚ} {b : Bool}

/-- Even within the bump interval, both widths live on each side. -/
def Room (L : Layout P) (j a : ℚ) (b : Bool) (x : Qty) (z d : ℚ) : Prop :=
  ∀ u ∈ Icc 0 (z + 2 * d), ∀ c : Bool,
    XP.Live (side (twin P) c) a (part (twin P) c x) (yaw b u c) ∧
    XP.Live (side (twin P) c) a (part (twin P) c x - overhead L j c) (yaw b u c)

lemma Shelf.eventually_room {I : Type*} {f : Filter I} {d}
    (h : Shelf L j r) (ha : 0 < a) (hx : lease (strait P r) a b x z)
    (hd : Null f d) :
    ∀ᶠ i in f, Room L j a b x z (d i) := by
  have s := spare_part h.sound ha hx b
  have t := h.spare_after ha hx b
  rw [yaw, ite_eq_left rfl] at s t
  filter_upwards [s.runway hd,t.runway hd] with i hi hi'
  intro u hu c
  by_cases e : b = c
  · subst c
    rw [yaw, ite_eq_left rfl]
    exact ⟨hi u hu,hi' u hu⟩
  · rw [show yaw b u c = yaw b z c by simp [yaw,e]]
    exact ⟨(spare_part h.sound ha hx c).live, (h.spare_after ha hx c).live⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
