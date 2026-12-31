module

public import OAI.NumberTheory.Langlands.LMS.SceneAPI
import OAI.NumberTheory.Langlands.LMS.SceneConstruction.SceneRow
import OAI.NumberTheory.Langlands.LMS.Grading
import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic

/-!
# Scene bridge theorem
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LMS.SceneConstruction

open scoped Ac
variable {C : Ac.{0}} [Tensor C] [Rows C] {D : Ac.{0}}
  {S : LMS C} {v : Rows.View C D}
  {X Y Z : D} {A B E : Row C}

@[expose] public def dropLeft (hx : IsZeroA X) (Y : D) : IsoA (bip X Y) Y :=
  ⟨bip.snd, bip.inr, by
    apply bip.ext_in
    · exact (hx.eq_to _).trans (hx.eq_to _).symm
    · simp, by simp⟩

@[expose] public def dropRight (X : D) (hy : IsZeroA Y) : IsoA (bip X Y) X :=
  ⟨bip.fst, bip.inl, by
    apply bip.ext_in
    · simp
    · exact (hy.eq_to _).trans (hy.eq_to _).symm, by simp⟩

variable (r : ∀ X, Box S v X)

def Pair (x : (r X).P) (y : (r Y).P) (z : (r (bip X Y)).P) : Prop :=
  (arr r z bip.fst x ∧ arr r z bip.snd y) ∧
  (arr r x bip.inl z ∧ arr r y bip.inr z)

structure Grade (z : (r (bip X Y)).P) (x : (r X).P) (y : (r Y).P) : Prop where
  fst {Z : D} (w : (r Z).P) (f) : arr r x f w ↔ arr r z (bip.fst ≫ₐ f) w
  ker {Z : D} (w : (r Z).P) (f) : arr r w f y ↔ arr r w (f ≫ₐ bip.inr) z
  rk : rk z = rk x + rk y

section
variable (i : v.Frame X A) (j : v.Frame Y B)

theorem map_fst : (i.sum j).map i bip.fst = bip.fst := by
  simp [Rows.View.Frame.sum, Rows.View.Frame.map, bip.iso]

theorem map_snd : (i.sum j).map j bip.snd = bip.snd := by
  simp [Rows.View.Frame.sum, Rows.View.Frame.map, bip.iso]

theorem map_inl : i.map (i.sum j) bip.inl = bip.inl := by
  simp [Rows.View.Frame.sum, Rows.View.Frame.map, bip.iso]

theorem map_inr : j.map (i.sum j) bip.inr = bip.inr := by
  simp [Rows.View.Frame.sum, Rows.View.Frame.map, bip.iso]

theorem pair_pack (x : S A) (y : S B) :
    Pair r ((r X).pack i x) ((r Y).pack j y)
      ((r _).pack (i.sum j) (S.sum (i.same j) x y)) := by
  simp only [Pair, arr_pack, map_fst, map_snd, map_inl, map_inr]
  exact ⟨⟨S.stable_fst .., S.stable_snd ..⟩, S.stable_inl .., S.stable_inr ..⟩

theorem grade_pack (z : S (i.same j).sum) :
    Grade r ((r _).pack (i.sum j) z)
      ((r X).pack i (S.proj (i.same j) z)) ((r Y).pack j (S.rest (i.same j) z)) where
  fst {Z} w f := by
    by_cases h : IsZeroA Z
    · exact iff_of_true (arr_of_right r h) (arr_of_right r h)
    obtain ⟨_, ⟨k⟩⟩ := v.exists_frame h
    obtain ⟨_, rfl⟩ := ((r Z).pack k).surjective w
    rw [arr_pack, arr_pack, (i.sum j).map_seq i k, map_fst]
    exact S.stable_from_proj ..
  ker {Z} w f := by
    by_cases h : IsZeroA Z
    · exact iff_of_true (arr_of_left r h) (arr_of_left r h)
    obtain ⟨_, ⟨k⟩⟩ := v.exists_frame h
    obtain ⟨_, rfl⟩ := ((r Z).pack k).surjective w
    rw [arr_pack, arr_pack, k.map_seq j (i.sum j), map_inr]
    exact S.stable_to_rest ..
  rk := by simp only [Box.rk_pack]; exact (S.rk_grading ..).symm

end

theorem pair_exists (x : (r X).P) (y : (r Y).P) : ∃ z, Pair r x y z := by
  by_cases hx : IsZeroA X
  · obtain ⟨_, h, k, _⟩ := tr_exists r (dropLeft hx Y).symm y
    exact ⟨_, ⟨arr_of_right r hx, k⟩, arr_of_left r hx, h⟩
  by_cases hy : IsZeroA Y
  · obtain ⟨_, h, k, _⟩ := tr_exists r (dropRight X hy).symm x
    exact ⟨_, ⟨k, arr_of_right r hy⟩, h, arr_of_left r hy⟩
  obtain ⟨_, ⟨i⟩⟩ := v.exists_frame hx
  obtain ⟨_, ⟨j⟩⟩ := v.exists_frame hy
  obtain ⟨_, rfl⟩ := ((r X).pack i).surjective x
  obtain ⟨_, rfl⟩ := ((r Y).pack j).surjective y
  exact ⟨_, pair_pack r i j ..⟩

theorem grade_exists (z : (r (bip X Y)).P) :
    ∃ p : (r X).P × (r Y).P, Grade r z p.1 p.2 := by
  by_cases hx : IsZeroA X
  · obtain ⟨y, h, k, l⟩ := tr_exists r (dropLeft hx Y) z
    change arr r z bip.snd y at h
    change arr r y bip.inr z at k
    refine ⟨⟨0, y⟩, ?_, ?_, by simp [Box.rk_zero, l]⟩
    · intro _ _ f
      rw [hx.eq_from f]; simp [arr_zero]
    · intro _ _ _
      exact ⟨fun a => arr_seq r a k, fun a => by simpa using arr_seq r a h⟩
  by_cases hy : IsZeroA Y
  · obtain ⟨x, h, k, l⟩ := tr_exists r (dropRight X hy) z
    change arr r z bip.fst x at h
    change arr r x bip.inl z at k
    refine ⟨⟨x, 0⟩, ?_, ?_, by simp [Box.rk_zero, l]⟩
    · intro _ _ _
      exact ⟨fun a => arr_seq r h a, fun a => by simpa using arr_seq r k a⟩
    · intro _ _ f
      rw [hy.eq_to f]; simp [arr_zero]
  obtain ⟨_, ⟨i⟩⟩ := v.exists_frame hx
  obtain ⟨_, ⟨j⟩⟩ := v.exists_frame hy
  obtain ⟨w, rfl⟩ := ((r _).pack (i.sum j)).surjective z
  exact ⟨⟨_, _⟩, grade_pack r i j w⟩

open Arrows

def arrow : ArrowSys (fun X => (r X).P) where
  arr := arr r
  arr_zero _ _ := arr_zero r
  arr_add := arr_add r
  arr_neg := arr_neg r
  arr_id := arr_id r
  arr_seq := arr_seq r
  pair x y := (pair_exists r x y).choose
  pair_fst x y := (pair_exists r x y).choose_spec.1.1
  pair_snd x y := (pair_exists r x y).choose_spec.1.2
  pair_inl x y := (pair_exists r x y).choose_spec.2.1
  pair_inr x y := (pair_exists r x y).choose_spec.2.2
  tr := tr r
  tr_hom e x := (tr_spec r e x).1
  tr_inv e x := (tr_spec r e x).2.1
  fst z := (grade_exists r z).choose.1
  ker z := (grade_exists r z).choose.2
  arr_fst := (grade_exists r _).choose_spec.fst _ _
  arr_ker := (grade_exists r _).choose_spec.ker _ _

theorem fst_eq {z : (r (bip X Y)).P} {x y} (h : Grade r z x y) :
    x = (arrow r).fst z := by
  suffices ∀ t, x ≤ t ↔ (arrow r).fst z ≤ t from
    le_antisymm ((this _).mpr le_rfl) ((this _).mp le_rfl)
  intro t
  rw [← arr_id, h.fst, ← (arrow r).arr_id, (arrow r).arr_fst]; rfl

theorem ker_eq {z : (r (bip X Y)).P} {x y} (h : Grade r z x y) :
    y = (arrow r).ker z := by
  suffices ∀ t, t ≤ y ↔ t ≤ (arrow r).ker z from
    le_antisymm ((this _).mp le_rfl) ((this _).mpr le_rfl)
  intro t
  rw [← arr_id, h.ker, ← (arrow r).arr_id, (arrow r).arr_ker]; rfl

@[instance_reducible]
def scene : Scene D where
  P X := (r X).P
  rk_zero X := (r X).rk_zero
  arrow := arrow r
  grading := {
    split z := (grade_exists r z).choose_spec.rk
    swap x := (tr_spec r _ x).2.2
    assoc x := (tr_spec r _ x).2.2
  }
  origin := origin r
  arr_shift := arr_shift r

theorem cone [S.Cone] : (scene r).IsCone where
  cone X := (r X).cone inferInstance
  arr_dilate _ := arr_dilate r _

def bridge : SceneBridge S v (scene r) where
  pack := (r _).pack
  cone _ := cone r
  mass := (r _).mass
  rk_pack := (r _).rk_pack
  dist_pack_sq := (r _).dist_pack_sq
  pack_zero := (r _).pack_zero
  pack_shift := (r _).pack_shift
  arr_iff i j f x y := arr_pack r i j x y f
  pack_act i j e x := by
    have h := tr_pack r i j e x
    exact ((arrow r).tr_eq ..).mpr ⟨h.1, h.2.1⟩ |>.symm
  pack_sum i j x y := by
    have h := pair_pack r i j x y
    exact le_antisymm (((arrow r).le_pair ..).mpr h.1) (((arrow r).pair_le ..).mpr h.2)
  pack_proj i j z := fst_eq r (grade_pack r i j z)
  pack_rest i j z := ker_eq r (grade_pack r i j z)

end OAI.NumberTheory.Langlands.LMS.SceneConstruction

namespace OAI.NumberTheory.Langlands.LMS

open SceneConstruction

public theorem sceneTheory : SceneTheory where
  exists_bridge S v :=
    ⟨_, ⟨bridge (fun X => Classical.choice (Box.nonempty S v X))⟩⟩

end OAI.NumberTheory.Langlands.LMS
