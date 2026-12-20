module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Realize
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heat

/-!
# Heating: exhibiting the bars

Goal along the way to a Heat: the finite windows on a two-sided tower,
with their carriers realized explicitly as quotients by the finite depth
suffixes. The length reads leaks; maps, rolls and trim induce semilinear
maps between windows in the precise sense specified below.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ} [H.Rolls]
variable {X Y Z : H.Obj} {B : G.R} {D : Stage} {M : D.Motion}
variable {a b c d : ℝ}

open Realize

def left (X : H.Obj) (d : ℝ) : X.Sub := X.rollIm (G.ofReal d)

abbrev Band (X : H.Obj) (d : ℝ) := X.El here ⧸ sg (left X d)

def q (X : H.Obj) (d) : X.El here →+ Band X d :=
  QuotientAddGroup.mk' _

theorem q_surj (X : H.Obj) (d) : Function.Surjective (q X d) :=
  QuotientAddGroup.mk'_surjective _

theorem q_zero {x} : q X d x = 0 ↔ x ∈ₕ left X d :=
  QuotientAddGroup.eq_zero_iff _

def bandCut (X : H.Obj) (d : ℝ) (U : X.Sub) : AddSubgroup (Band X d) :=
  (sg U).map (q X d)

theorem q_mem {U : X.Sub} (h : left X d ≤ U) (x : X.El here) :
    q X d x ∈ bandCut X d U ↔ x ∈ₕ U := by
  rw [bandCut, AddSubgroup.mem_map]
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, e⟩
  have hx : x - y ∈ₕ left X d := q_zero.mp (by rw [map_sub, e, sub_self])
  simpa using U.add_mem (h hx) hy

structure Reads (m : D.Mark (Band X d)) : Prop where
  adm (U) : D.adm m (bandCut X d U)
  weight (U) : HasSt (U.leak (left X d)) (D.wt m (bandCut X d U))
  lifts (V) : D.adm m V → ∃ U, bandCut X d U = V

structure Deep (B : G.R) : Prop where
  pos : 0 < B
  large : 1 ≺ B

structure Vessel (H : HX G κ) [H.Rolls] (B : G.R) (M : D.Motion) where
  deep : Deep B
  mark {X : H.Obj} : Bar B X → (a b : ℝ) → D.Mark (Band X (b-a))
  reads {X : H.Obj} (h : Bar B X) (a b : ℝ) : Reads (mark h a b)
  slide {X Y : H.Obj} (h : Bar B X) (k : Bar B Y) (f : X ⟶ₕ Y) (s) {a b c d : ℝ} :
    c ≤ a+s → d ≤ b+s →
    ∃ g, M.Semi s ⟨_, mark h a b⟩ ⟨_, mark k c d⟩ g ∧
      ∀ x, g (q X (b-a) x) = q Y (d-c) ((f x).roll (G.ofReal (a+s-c)))

theorem left_zero (X : H.Obj) : left X 0 = ⊤ := by
  rw [left, St.cast_zero, HX.Obj.rollIm_zero]

theorem left_anti (X : H.Obj) : Antitone (left X) :=
  fun _ _ h => X.rollIm_anti ((St.cast_le ..).mpr h)

open St in
theorem Deep.upper (h : Deep B) (r : ℝ) : G.ofReal r ≤ B := by
  trop [h.pos, h.large]

theorem cast_nn {r : ℝ} (h : 0 ≤ r) : 0 ≤ G.ofReal r := by
  shadow_part G.R at h; exact h

theorem back_rollIm (h : Bar B X) {s t : G.R} (hs : 0 ≤ s) (ht : t ≤ B) :
    (X.rollIm t).back s = X.rollIm (t-s) := by
  obtain ⟨_, hx, _⟩ := h
  rw [hx.im, hx.im]
  unfold HX.Obj.rollKer
  rw [HX.Obj.Sub.back_back _ (sub_nonneg.mpr ht) hs, sub_sub_eq_add_sub, add_sub_right_comm]

theorem left_back (hB : Deep B) (h : Bar B X) (ha : 0 ≤ a) (d : ℝ) :
    (left X d).back (G.ofReal a) = left X (d-a) := by
  rw [left, left, St.cast_sub, back_rollIm h (cast_nn ha) (hB.upper d)]

open St in
theorem small_prefix (h : Bar B X) (d : ℝ) :
    (⊤ : X.Sub).leak (left X d) ≼ 1 := by
  obtain ⟨_, hx, m⟩ := h
  rw [left, hx.leak_rollIm hx]
  trop [hx.nonneg]

end OAI.NumberTheory.ShaFiniteness.RC.Heating
