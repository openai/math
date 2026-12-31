module

public import OAI.NumberTheory.Langlands.PP.Mark
import OAI.NumberTheory.Langlands.CutsModel
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Subquotients of predicate systems

Given a track `t : S.Track`, we define the system `t.pp` on the same wires, where
the predicate lattice at `X` is now the interval `[t.lo X, t.hi X]`.
-/

namespace OAI.NumberTheory.Langlands.PP.Track

variable {C : Ac} {S : PP C} (t : S.Track) {X Y : C}

@[expose] public section

/-- Predicates on the subquotient. -/
structure Cut (X : C) where
  val : S.pred X
  lower : t.lo X ≤ val
  upper : val ≤ t.hi X

theorem Cut.ext {t : S.Track} {x y : t.Cut X} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : Lattice (t.Cut X) where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := Cut.ext (le_antisymm h k)
  inf x y := ⟨x.val ⊓ y.val, le_inf x.lower y.lower, inf_le_left.trans x.upper⟩
  sup x y := ⟨x.val ⊔ y.val, x.lower.trans le_sup_left, sup_le x.upper y.upper⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le

instance : BoundedOrder (t.Cut X) where
  bot := ⟨t.lo X, le_rfl, t.le X⟩
  top := ⟨t.hi X, t.le X, le_rfl⟩
  bot_le x := x.lower
  le_top x := x.upper

/-- Data of the subquotient system. -/
@[instance_reducible] def raw : RawPP C where
  pred := t.Cut
  latt := inferInstance
  bound := inferInstance
  map {_ Y} f x :=
    ⟨S.map f x.val ⊔ t.lo Y, le_sup_right,
      sup_le ((S.map_mono f x.upper).trans (t.hi.stable f)) (t.le Y)⟩
  pre {X _} f y :=
    ⟨S.pre f y.val ⊓ t.hi X,
      le_inf (S.map_le_iff.mp ((t.lo.stable f).trans y.lower)) (t.le X),
      inf_le_right⟩

end

/-! To realize it, take quotients in an ambient model. -/

noncomputable section
open scoped Ac

private abbrev upperGroup (X : C) := S.model.subgroup (t.hi X)
private def lowerGroup (X : C) : AddSubgroup (t.upperGroup X) :=
  (S.model.subgroup (t.lo X)).comap (t.upperGroup X).subtype

private def up (f : Mor X Y) : t.upperGroup X →+ t.upperGroup Y :=
  ((S.model.act f).comp (t.upperGroup X).subtype).codRestrict _ fun x =>
    S.model.mono (t.hi.stable f) (S.model.map_mem f x.property)

private abbrev window (X : C) := t.upperGroup X ⧸ t.lowerGroup X
private def proj : t.upperGroup X →+ t.window X :=
  QuotientAddGroup.mk' _

private theorem onto : Function.Surjective (t.proj (X := X)) :=
  QuotientAddGroup.mk_surjective

private theorem proj_zero (x : t.upperGroup X) :
    t.proj x = 0 ↔ S.model.mem (t.lo X) x := QuotientAddGroup.eq_zero_iff _

private def act (f : Mor X Y) : t.window X →+ t.window Y :=
  QuotientAddGroup.map _ _ (t.up f) fun _ h =>
    S.model.mono (t.lo.stable f) (S.model.map_mem f h)

private theorem act_proj (f : Mor X Y) (x : t.upperGroup X) :
    t.act f (t.proj x) = t.proj (t.up f x) := rfl

private def mem (p : t.Cut X) (z : t.window X) : Prop :=
  ∃ x : t.upperGroup X, S.model.mem p.val x ∧ t.proj x = z

private theorem mem_proj (p : t.Cut X) (x : t.upperGroup X) :
    t.mem p (t.proj x) ↔ S.model.mem p.val x := by
  constructor
  · rintro ⟨y, h, e⟩
    have hd := (t.proj_zero (x - y)).mp (by rw [map_sub, e, sub_self])
    change S.model.mem _ (x.val - y.val) at hd
    simpa only [sub_add_cancel] using S.model.add_mem (S.model.mono p.lower hd) h
  · exact fun h => ⟨x, h, rfl⟩

private theorem mem_sup (p q : t.Cut X) (w : t.window X) :
    t.mem (p ⊔ q) w ↔ ∃ x y, t.mem p x ∧ t.mem q y ∧ x + y = w := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, y, hx, hy, h⟩ := (S.model.mem_sup p.val q.val _).mp hz
    let a : t.upperGroup X := ⟨x, S.model.mono p.upper hx⟩
    let b : t.upperGroup X := ⟨y, S.model.mono q.upper hy⟩
    have hab : a + b = z := Subtype.ext h
    exact ⟨_, _, (t.mem_proj p a).mpr hx, (t.mem_proj q b).mpr hy, by rw [← map_add, hab]⟩
  · rintro ⟨_, _, ⟨a, hx, rfl⟩, ⟨b, hy, rfl⟩, rfl⟩
    rw [← map_add, mem_proj]
    exact (S.model.mem_sup ..).mpr ⟨_, _, hx, hy, rfl⟩

private theorem mem_map (f : Mor X Y) (p : t.Cut X) (w : t.window Y) :
    t.mem (t.raw.map f p) w ↔ ∃ x, t.mem p x ∧ t.act f x = w := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x', y, hx', hy, h⟩ :=
      (S.model.mem_sup (S.map f p.val) (t.lo Y) _).mp hz
    obtain ⟨x, hx, rfl⟩ := (S.model.mem_map ..).mp hx'
    let a : t.upperGroup X := ⟨x, S.model.mono p.upper hx⟩
    let b : t.upperGroup Y := ⟨y, S.model.mono (t.le Y) hy⟩
    have hab : t.up f a + b = z := Subtype.ext h
    exact ⟨_, (t.mem_proj p a).mpr hx, by rw [act_proj, ← hab, map_add,
      (t.proj_zero b).mpr hy, add_zero]⟩
  · rintro ⟨_, ⟨a, hx, rfl⟩, rfl⟩
    rw [act_proj, mem_proj]
    change S.model.mem (S.map f p.val ⊔ t.lo Y) _
    exact S.model.mono le_sup_left (S.model.map_mem f hx)

private def model : t.raw.Model where
  El := t.window
  act := t.act
  act_aid z := by
    obtain ⟨x, rfl⟩ := t.onto z
    rw [act_proj]
    exact congrArg t.proj (Subtype.ext (S.model.act_aid _))
  act_seq f g z := by
    obtain ⟨x, rfl⟩ := t.onto z
    rw [act_proj, act_proj, act_proj]
    exact congrArg t.proj (Subtype.ext (S.model.act_seq ..))
  act_add f g z := by
    obtain ⟨x, rfl⟩ := t.onto z
    rw [act_proj, act_proj, act_proj, ← map_add]
    exact congrArg t.proj (Subtype.ext (S.model.act_add ..))
  mem := t.mem
  le_iff p q := by
    change p.val ≤ q.val ↔ _
    constructor
    · rintro h _ ⟨x, hx, rfl⟩
      exact ⟨x, S.model.mono h hx, rfl⟩
    · intro h
      refine (S.le_iff ..).mpr fun x hx => ?_
      let a : t.upperGroup _ := ⟨x, S.model.mono p.upper hx⟩
      exact (t.mem_proj q a).mp (h _ ⟨a, hx, rfl⟩)
  mem_top z := by
    obtain ⟨x, rfl⟩ := t.onto z
    exact ⟨x, x.property, rfl⟩
  mem_bot z := by
    obtain ⟨x, rfl⟩ := t.onto z
    exact (t.mem_proj ..).trans (t.proj_zero x).symm
  mem_inf p q z := by
    obtain ⟨x, rfl⟩ := t.onto z
    rw [mem_proj, mem_proj, mem_proj]
    exact S.model.mem_inf ..
  mem_sup := t.mem_sup
  mem_map := t.mem_map
  mem_pre {X _} f q z := by
    obtain ⟨x, rfl⟩ := t.onto z
    rw [mem_proj, act_proj, mem_proj]
    change S.model.mem (S.pre f q.val ⊓ t.hi X) x.val ↔ _
    rw [S.model.mem_inf, S.model.mem_pre]
    exact and_iff_left x.property
  mem_neg p z := by
    obtain ⟨x, rfl⟩ := t.onto z
    rw [← _root_.map_neg, mem_proj, mem_proj]
    exact S.model.mem_neg ..

end

@[expose] public section

theorem sound : t.raw.Sound := ⟨t.model⟩

/-- Predicate system on a subquotient. -/
@[instance_reducible] def pp : PP C := ⟨t.raw, t.sound⟩

variable {t}

theorem ext {x y : t.pp.pred X} (h : x.val = y.val) : x = y := Cut.ext h

@[simp] theorem val_le {x y : t.pp.pred X} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp] theorem val_lt {x y : t.pp.pred X} : x.val < y.val ↔ x < y := by
  rw [lt_iff_le_not_ge, val_le, val_le, ← lt_iff_le_not_ge]

@[simp] theorem val_bot (t : S.Track) (X : C) : (⊥ : t.pp.pred X).val = t.lo X := rfl

@[simp] theorem val_top (t : S.Track) (X : C) : (⊤ : t.pp.pred X).val = t.hi X := rfl

@[simp] theorem val_sup (x y : t.pp.pred X) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp] theorem val_inf (x y : t.pp.pred X) : (x ⊓ y).val = x.val ⊓ y.val := rfl

@[simp] theorem val_map (f : Mor X Y) (x : t.pp.pred X) :
    (t.pp.map f x).val = S.map f x.val ⊔ t.lo Y := rfl

@[simp] theorem val_pre (f : Mor X Y) (y : t.pp.pred Y) :
    (t.pp.pre f y).val = S.pre f y.val ⊓ t.hi X := rfl

/-- Trace of an ambient predicate on a subquotient. -/
def grade (t : S.Track) (p : S.pred X) : t.pp.pred X :=
  ⟨p ⊓ t.hi X ⊔ t.lo X, le_sup_right, sup_le inf_le_right (t.le X)⟩

@[simp] theorem val_grade (t : S.Track) (p : S.pred X) :
    (t.grade p).val = p ⊓ t.hi X ⊔ t.lo X := rfl

end

end OAI.NumberTheory.Langlands.PP.Track
