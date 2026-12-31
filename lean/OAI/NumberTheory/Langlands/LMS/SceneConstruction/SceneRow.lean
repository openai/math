module

public import OAI.NumberTheory.Langlands.LMS.SceneAPI
import OAI.NumberTheory.Langlands.LMSStable
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.Weight.BTWeight
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Building the scene rows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LMS.SceneConstruction

open Geometry.Langlands

open scoped Ac
variable {C : Ac.{0}} [Tensor C] [Rows C] {D : Ac.{0}}
  {S : LMS C} {v : Rows.View C D}
  {X Y Z : D} {A B E : Row C}

structure Box (S : LMS C) (v : Rows.View C D) (X : D) where
  P : Type
  [lattice : Lattice P]
  [ranked : Ranked P]
  [rankCC : RankCC P]
  [zero : Zero P]
  [bt : BT P]
  [metric : MetricSpace P]
  [cat : CAT0 P]
  [btMetric : BTMetric P]
  rk_zero : rk (0 : P) = 0
  sub : IsZeroA X → Subsingleton P
  cone : S.Cone → BTCone P
  pack {A : _} (i : v.Frame X A) : S A ≃o P
  mass {A : _} (i : v.Frame X A) : BT.mass P = A.dim
  rk_pack {A : _} (i : v.Frame X A) (x) : rk (pack i x) = A.dim * rk x
  dist_pack_sq {A : _} (i : v.Frame X A) (x y) :
    dist (pack i x) (pack i y) ^ 2 = A.dim * dist x y ^ 2
  pack_zero {A : _} (i : v.Frame X A) : pack i 0 = 0
  pack_shift {A : _} (i : v.Frame X A) (x t) : pack i (shift x t) = shift (pack i x) t
  pack_dilate [S.Cone] {A : _} (i : v.Frame X A) (t x) :
    pack i (dilate t x) = dilate t (pack i x)
  natural {A B : _} (i : v.Frame X A) (j : v.Frame X B) (x) :
    pack j (S.act (i.mapIso j (.refl X)) x) = pack i x

namespace Box

attribute [instance] lattice ranked rankCC zero bt metric cat btMetric

private theorem of_zero (hx : IsZeroA X) : Nonempty (Box S v X) := by
  let : Ranked Unit := {
    rk _ := 0
    rk_strictMono _ _ h := (lt_irrefl _ h).elim
    rk_sup_add_rk_inf _ _ := rfl
  }
  let : BT Unit := {
    mass := 0
    mass_nonneg := le_rfl
    shift x _ := x
    shift_zero _ := rfl
    shift_shift _ _ _ := rfl
    shift_mono _ _ := le_rfl
    rk_shift _ _ := by rw [zero_mul, add_zero]
    integrable_gap x y := by simp
  }
  have : BTMetric Unit := ⟨fun _ _ => by simp [d₂]⟩
  have := BTMetric.rankCC Unit
  have : BTCone Unit := {
    comparison x _ _ _ _ := ⟨x, fun _ => by simp⟩
    similar _ _ _ _ _ := by simp
    radial x _ _ := ⟨x, by simp [IsRadialPoint]⟩
    dilate_mono _ _ _ _ := le_rfl
  }
  refine ⟨{
    P := Unit
    rk_zero := rfl
    sub _ := inferInstance
    cone _ := inferInstance
    pack i := (i.not_isZero hx).elim
    mass i := ?_
    rk_pack i := ?_
    dist_pack_sq i := ?_
    pack_zero i := ?_
    pack_shift i := ?_
    pack_dilate i := ?_
    natural i := ?_
  }⟩ <;> exact (i.not_isZero hx).elim

theorem nonempty (S : LMS C) (v : Rows.View C D) (X : D) : Nonempty (Box S v X) := by
  by_cases hx : IsZeroA X
  · exact of_zero hx
  obtain ⟨A, ⟨k⟩⟩ := v.exists_frame hx
  have := BTMetric.rankCC (S A)
  let d : PosReal := ⟨A.dim, A.dim_pos⟩
  exact ⟨{
    P := Weight d (S A)
    rk_zero := by simp
    sub h := (hx h).elim
    cone h := inferInstance
    pack i := (S.actIso (i.mapIso k (.refl X))).trans Weight.valOrderIso.symm
    mass i := by simpa [d] using k.dim_eq i
    rk_pack i x := by
      change A.dim * rk (S.act _ x) = _
      rw [S.rk_act, k.dim_eq i]
    dist_pack_sq i x y := by
      rw [Weight.dist_sq]
      change A.dim * dist (S.act _ x) (S.act _ y) ^ 2 = _
      rw [S.dist_act, k.dim_eq i]
    pack_zero _ := Weight.ext (S.act_zero _)
    pack_shift _ x t := Weight.ext (S.act_shift _ x t)
    pack_dilate _ t x := Weight.ext (by rw [Weight.val_dilate]; exact S.act_dilate _ x t)
    natural i j x := Weight.ext (by
      change S.act _ (S.act _ x) = S.act _ x
      rw [← S.act_trans]
      congr 2
      apply Row.Iso.ext
      change i.map j (aid X) ≫ₐ j.map k (aid X) = i.map k (aid X)
      simp [← Rows.View.Frame.map_seq])
  }⟩

end Box

variable (r : ∀ X, Box S v X)

def arr (x : (r X).P) (f : Mor X Y) (y : (r Y).P) : Prop :=
  ∀ A B (i : v.Frame X A) (j : v.Frame Y B),
    S.Stable (i.same j) (((r X).pack i).symm x) (i.map j f) (((r Y).pack j).symm y)

theorem arr_pack (i : v.Frame X A) (j : v.Frame Y B) (x : S A) (y : S B) (f : Mor X Y) :
    arr r ((r X).pack i x) f ((r Y).pack j y) ↔ S.Stable (i.same j) x (i.map j f) y := by
  constructor
  · intro h; simpa using h _ _ i j
  · intro h _ _ k l
    rw [← (r X).natural i k, ← (r Y).natural j l, OrderIso.symm_apply_apply,
      OrderIso.symm_apply_apply]
    exact (S.stable_act_iff _ _ _ _ _ (by
      rw [Rows.View.Frame.mapIso_hom, Rows.View.Frame.mapIso_hom]
      simp [← Rows.View.Frame.map_seq])).mpr h

variable {x : (r X).P} {y : (r Y).P} {z : (r Z).P} {f : Mor X Y}

theorem arr_zero : arr r x 0 y :=
  fun _ _ i j => by rw [i.map_zero]; exact S.stable_zero ..

theorem arr_add {g : Mor X Y} (h : arr r x f y) (h' : arr r x g y) :
    arr r x (f + g) y :=
  fun _ _ i j => by rw [i.map_add]; exact (h _ _ i j).add (h' _ _ i j)

theorem arr_neg (h : arr r x f y) : arr r x (-f) y :=
  fun _ _ i j => by rw [i.map_neg]; exact (h _ _ i j).neg

theorem arr_of_left (hx : IsZeroA X) : arr r x f y := fun _ _ i => (i.not_isZero hx).elim

theorem arr_of_right (hy : IsZeroA Y) : arr r x f y := fun _ _ _ j => (j.not_isZero hy).elim

theorem arr_id {x' : (r X).P} : arr r x (aid X) x' ↔ x ≤ x' := by
  by_cases hx : IsZeroA X
  · have := (r X).sub hx
    exact iff_of_true (arr_of_left r hx) (Subsingleton.elim ..).le
  obtain ⟨_, ⟨i⟩⟩ := v.exists_frame hx
  obtain ⟨_, rfl⟩ := ((r X).pack i).surjective x
  obtain ⟨_, rfl⟩ := ((r X).pack i).surjective x'
  simp [arr_pack]

theorem arr_seq {g : Mor Y Z} (h : arr r x f y) (h' : arr r y g z) :
    arr r x (f ≫ₐ g) z := by
  by_cases hy : IsZeroA Y
  · rw [hy.eq_from g]; simp [arr_zero]
  obtain ⟨_, ⟨j⟩⟩ := v.exists_frame hy
  intro _ _ i k
  rw [i.map_seq j k]
  exact (h _ _ i j).seq (h' _ _ j k)

theorem origin (f : Mor X Y) : arr r 0 f 0 := by
  intro _ _ i j
  rw [← (r X).pack_zero i, ← (r Y).pack_zero j, OrderIso.symm_apply_apply,
    OrderIso.symm_apply_apply]
  exact S.stable_zero_zero ..

theorem arr_shift (t : ℝ) (h : arr r x f y) : arr r (shift x t) f (shift y t) := by
  intro _ _ i j
  obtain ⟨_, rfl⟩ := ((r X).pack i).surjective x
  obtain ⟨_, rfl⟩ := ((r Y).pack j).surjective y
  rw [← Box.pack_shift, ← Box.pack_shift, OrderIso.symm_apply_apply,
    OrderIso.symm_apply_apply]
  exact ((arr_pack ..).mp h).shift _

theorem arr_dilate [S.Cone] (t : ℝ) (h : arr r x f y) :
    arr r (dilate t x) f (dilate t y) := by
  intro _ _ i j
  obtain ⟨_, rfl⟩ := ((r X).pack i).surjective x
  obtain ⟨_, rfl⟩ := ((r Y).pack j).surjective y
  rw [← Box.pack_dilate, ← Box.pack_dilate, OrderIso.symm_apply_apply,
    OrderIso.symm_apply_apply, Stable, S.sum_dilate, S.act_dilate,
    ((arr_pack ..).mp h).eqn]

theorem rk_zero_obj (hx : IsZeroA X) (x : (r X).P) : rk x = 0 := by
  have := (r X).sub hx
  rw [Subsingleton.elim x 0, (r X).rk_zero]

def Tr (e : IsoA X Y) (x : (r X).P) (y : (r Y).P) : Prop :=
  arr r x e.hom y ∧ arr r y e.inv x ∧ rk y = rk x

theorem tr_pack (i : v.Frame X A) (j : v.Frame Y B) (e : IsoA X Y) (x : S A) :
    Tr r e ((r X).pack i x) ((r Y).pack j (S.act (i.mapIso j e) x)) := by
  rw [Tr, arr_pack, arr_pack, Box.rk_pack, Box.rk_pack, S.rk_act, (i.mapIso j e).dim_eq]
  refine ⟨S.stable_act x (i.mapIso j e), ?_, rfl⟩
  have : j.map i e.inv = (i.mapIso j e).inv := by
    simp [Rows.View.Frame.mapIso, Rows.View.Frame.map, AF.iso]
  rw [this]
  exact S.stable_act_inv ..

theorem tr_exists (e : IsoA X Y) (x : (r X).P) : ∃ y, Tr r e x y := by
  by_cases hx : IsZeroA X
  · exact ⟨0, arr_of_left r hx, arr_of_right r hx,
      (r Y).rk_zero.trans (rk_zero_obj r hx x).symm⟩
  obtain ⟨_, ⟨i⟩⟩ := v.exists_frame hx
  obtain ⟨_, rfl⟩ := ((r X).pack i).surjective x
  exact ⟨_, tr_pack r i (i.transport e) ..⟩

def tr (e : IsoA X Y) (x : (r X).P) : (r Y).P :=
  (tr_exists r e x).choose

theorem tr_spec (e : IsoA X Y) (x : (r X).P) : Tr r e x (tr r e x) :=
  (tr_exists r e x).choose_spec

end OAI.NumberTheory.Langlands.LMS.SceneConstruction
