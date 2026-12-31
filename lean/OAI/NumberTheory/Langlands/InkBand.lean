module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Hit
import OAI.NumberTheory.Langlands.FirstDetect

/-! # The test for uniqueness on a band -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

private lemma detect_one {I : Type} {n : I → ℝ} (R : AR n)
    {X : R.C} {U V : Sb (R.gen X)} (v : I)
    (hu : R.d X U ≠ ⊥) (hv : R.d X V ≠ ⊥)
    (h : ∀ b : ℝ, ∃ t > b, R.sp v U 0 t ≤ R.sp v V 0 t) :
    U ≤ V := by
  obtain ⟨c,hc⟩ := R.exists_loss_cap v (aid X) hu hv
  apply gap_eq_zero.mp
  apply le_antisymm _ (gap_nonneg ..)
  by_contra! hp
  obtain ⟨t,ht,hsp⟩ := h (max 0 (c / gap U V))
  obtain ⟨ht,hk⟩ := max_lt_iff.mp ht
  have := hc 0 t
  unfold AR.loss at this
  simp [max_eq_left ht.le, gap_eq_zero.mpr hsp] at this
  exact hk.not_ge ((le_div_iff₀ hp).mpr this)

namespace ArithmeticIntersections.First
open EN

lemma InSegment.low {K : LabelKit} {G : Geo K} {A : ALab K}
    {H : ℝ} {y : State G A.lab} (h : InSegment A H y) : Emits A y 0 := by
  rw [← anchor_zero]
  exact h.1.low

variable [Fire] {o : OrdFrame} {F : GField} {m : o.Axes} {w : o.Width}
    {p : Nat.Primes} (L : Disk o p)

lemma Disk.face_segment {H : ℝ} (hp : 0 ≤ H) (x : L.Sheet F m w 0 H) :
    InSegment _ H (L.face x).state := by
  have r := L.W.range_readWire (wire F m w) 0 H
  conv_rhs at r => rw [max_eq_right hp]
  exact ⟨(Em.caps_iff ..).mpr ⟨hp,r.le (Set.mem_range_self x)⟩,(L.face x).emits⟩

lemma Disk.face_lon {H : ℝ} (x : L.Sheet F m w 0 H) :
    lon (L.face x).state = rk x := by
  have z := (L.W.lens ..).rk_readWire (wire F m w) x
  rw [zero_mul, add_zero] at z
  exact z

namespace Console

variable {B : Base} {T : PlaceTower}
    {N : Sky o.kit B.R} [B.Regular] [N.Good] (S : Console T N)

local notation "A" => vecLab F m w

lemma ink_cut (x : S.base.Slab F m w) :
    IsCut A (S.ink x).state := by
  have z := (S.rated.indicators.range_readWire (wire F m w)).le (Set.mem_range_self x)
  refine ⟨⟨(Em.caps_iff ..).mpr ⟨zero_le_one, ?_, z.2.1⟩,(S.ink x).emits⟩,z.2.2.symm⟩
  rw [Em.c_zero]
  exact z.1

variable {x y : State N.gen (vecLab F m w).lab}

lemma ink_range (hx : IsCut A x) :
    ∃ z : S.base.Slab F m w, (S.ink z).state = x := by
  let z : Em N.gen A := ⟨x, ⟨_,_,hx.1.1⟩, hx.1.2⟩
  have h := (z.caps_iff ..).mp hx.1.1
  rw [Em.c_zero] at h
  obtain ⟨_,e⟩ : z ∈ Set.range _ :=
    (S.rated.indicators.range_readWire (wire F m w)).ge ⟨h.2.1,h.2.2,hx.2.symm⟩
  exact ⟨_,congrArg Em.state e⟩

variable {n : ℕ} (v : AbovePrime (T.K n) p)
local notation "R" z:max t:max => Band.reduce (Rated.world T N n) z v.val t
include S

lemma reduce_ink (z : S.base.Slab F m w) (t : ℝ) :
    R (S.ink z).state t = ((S.disk v).face (S.base.sp n v.1 z 0 t)).state :=
  S.ink_sp v z t

lemma reduce_segment (hx : IsCut A x) {t : ℝ} (ht : 0 ≤ t) :
    InSegment A t (R x t) := by
  obtain ⟨z,rfl⟩ := S.ink_range hx
  rw [S.reduce_ink]
  exact (S.disk v).face_segment ht _

lemma reduce_lon (hx : IsCut A x) {t : ℝ} (ht : 0 ≤ t) :
    lon (R x t) = t * lon x := by
  obtain ⟨z,rfl⟩ := S.ink_range hx
  rw [S.reduce_ink, Disk.face_lon, S.base.rk_sp _ _ ht, sub_zero, S.ink_rank]

lemma unique (hx : IsCut A x) (hy : IsCut A y)
    (fx : N.height x < ⊤) (fy : N.height y < ⊤) (he : lon x = lon y)
    (h : ∀ b : ℝ, ∃ t > b, Emits A (R y t) (R x t)) :
    x = y := by
  obtain ⟨x,rfl⟩ := S.ink_range hx
  obtain ⟨y,rfl⟩ := S.ink_range hy
  rw [S.ink_height, S.base.finite_iff] at fx fy
  rw [S.ink_rank,S.ink_rank] at he
  simp_rw [S.reduce_ink,Disk.emits_face] at h
  exact congrArg (fun w => (S.ink w).state) (eq_of_le_of_rk_ge (detect_one (S.base.ar n) v.1 fx fy h) he.ge)

end Console
end ArithmeticIntersections.First
end OAI.NumberTheory.Langlands
