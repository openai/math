module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Hatch

/-!
# Splitting local and global
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory Pre

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {M N : Vest D} {ι : Type}

def Vector.extra : Vector X (Option ι) ≃ₗ[Scalar X] Scalar X × Vector X ι where
  toFun v := (Vector.coeff v none, ⟨⟨fun x i => v.down x (some i),
    continuous_pi fun i => (Vector.coeff v (some i)).continuous⟩⟩)
  invFun p := ⟨⟨fun x j => j.elim (p.1 x) (p.2.down x),
    continuous_pi fun
      | none => p.1.continuous
      | some i => (Vector.coeff p.2 i).continuous⟩⟩
  left_inv _ := Vector.ext fun _ => funext fun
    | none => rfl
    | some _ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P : Raffia M)

namespace Raffia

def diff (p q : P.obj X) : M.obj X := ((P.regular p).2 q).choose

@[simp] theorem act_diff (p q : P.obj X) : P.act p (P.diff p q) = q :=
  ((P.regular p).2 q).choose_spec

@[simp] theorem diff_self (p : P.obj X) : P.diff p p = 0 :=
  (P.regular p).1 (by rw [act_diff, act_zero])

@[simp] theorem diff_act (p q : P.obj X) (z) :
    P.diff p (P.act q z) = P.diff p q + z :=
  (P.regular p).1 (by rw [act_diff, act_add, act_diff])

@[simp] theorem diff_res (f : Y ⟶ X) (p q : P.obj X) :
    M.res f (P.diff p q) = P.diff (P.res f p) (P.res f q) :=
  (P.regular (P.res f p)).1 (by rw [act_diff, ← natural, act_diff])

end Raffia

namespace Hatch

def mkAt (p : P.obj X) (c : Scalar X) (u : M.obj X) : Hatch P X where
  c := c
  v f q := M.res f u - restr f c • P.diff (P.res f p) q
  natural := by intros; simp [by_restr]
  affine := by intros; simp [smul_add, sub_add_eq_sub_sub]

def atOrigin (p : P.obj X) : Hatch P X ≃ₗ[Scalar X] Scalar X × M.obj X where
  toFun a := (a.c, a.v (𝟙 _) p)
  invFun b := mkAt P p b.1 b.2
  left_inv a := ext rfl fun _ f q => by
    change M.res f (a.v (𝟙 _) p) - _ = _
    rw [a.natural, Category.comp_id, ← a.affine, P.act_diff]
  right_inv b := Prod.ext rfl (by
    change M.res _ _ - _ = _
    simp)
  map_add' _ _ := rfl
  map_smul' c a := Prod.ext rfl (by
    change (c • a).v _ _ = _
    rw [v_smul, restr_id]; rfl)

theorem at_res (a : Hatch P X) (p : P.obj X) (f : Y ⟶ X) :
    atOrigin P (P.res f p) (res f a) =
      (restr f (atOrigin P p a).1, M.res f (atOrigin P p a).2) :=
  Prod.ext rfl (by
    change a.v (𝟙 _ ≫ f) _ = M.res f (a.v (𝟙 _) p)
    rw [a.natural, Category.id_comp, Category.comp_id])

def row (t : M.Rail ι X) (p : P.obj X) : (cone P).Rail (Option ι) X where
  run f := Vector.extra.trans
    ((LinearEquiv.prodCongr (.refl _ _) (t.run f)).trans (atOrigin P (P.res f p)).symm)
  natural g f v := by
    let u := Vector.extra v
    change res g ((atOrigin P (P.res f p)).symm (u.1, t.run f u.2)) =
      (atOrigin P (P.res (g ≫ f) p)).symm
        (restr g u.1, t.run (g ≫ f) (Vector.pull g u.2))
    rw [P.res_comp]
    apply (atOrigin P _).injective
    rw [at_res, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← t.natural]

end Hatch

theorem cone_flf [IsSite D] (h : M.FLF) : (cone P).FLF := by
  refine ⟨cone_sheafy h.1, fun X => ?_⟩
  exact ((P.inhabitedLocally X).and (h.2 X)).mono fun _ _ ⟨⟨p⟩, n, ⟨t⟩⟩ =>
    ⟨_, ⟨(Hatch.row P t p).relabel (Fintype.equivFin _)⟩⟩

def unit (D : Display k) : Vest D where
  obj X := ULift.{1} (Scalar X)
  res f s := ⟨restr f s.down⟩
  res_id _ := ULift.ext _ _ (restr_id _)
  res_comp _ _ _ := ULift.ext _ _ (restr_comp ..)
  res_add _ _ _ := rfl
  res_smul _ _ _ := rfl

def Vector.line : Vector X Unit ≃ₗ[Scalar X] ULift.{1} (Scalar X) where
  toFun v := ⟨Vector.coeff v ()⟩
  invFun c := ⟨⟨fun x _ => c.down x, continuous_pi fun _ => c.down.continuous⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unit_flf [IsSite D] : (unit D).FLF :=
  Vest.Rank.flf (ι := Unit)
    ⟨(Pre.up_sheafy (bare D ℂ)).mpr bare_sheafy, fun _ => Locally.all fun _ _ =>
      ⟨⟨fun _ => Vector.line, fun _ _ _ => rfl⟩⟩⟩

def aug : (cone P).Hom (unit D) :=
  ⟨fun _ => {
    toFun := fun a => ULift.up (Hatch.c a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }, fun _ _ => rfl⟩

theorem aug_loc (X : D.Test) :
    Locally X (fun Y _ => Function.Surjective ((aug P).app Y)) :=
  (P.inhabitedLocally X).mono fun _ _ ⟨p⟩ ⟨c⟩ => ⟨Hatch.mkAt P p c 0, rfl⟩

theorem affine_point (a : ∀ X, Hatch P X)
    (nat : ∀ {X Y} (f : Y ⟶ X), Hatch.res f (a X) = a Y)
    (ha : ∀ X, (a X).c = 1) : P.toPre.Glob := by
  let t (X : D.Test) : Patch P.toPre X := {
    at_ := fun {Y} _ p => (a Y).v (𝟙 _) p = 0
    stable := by
      intro Y Z _ p hp g
      have e := (a Y).natural (𝟙 _) g p
      rw [hp, M.res_zero, Category.comp_id] at e
      rw [← nat g, Hatch.v_res, Category.id_comp, ← e]
    unique := by
      intro Y _ p q hp hq
      obtain ⟨z, rfl⟩ := (P.regular p).2 q
      rw [Hatch.affine, hp, ha, restr_id, one_smul, sub_eq_zero] at hq
      rw [← hq, P.act_zero]
    covers := (P.inhabitedLocally X).mono fun Y _ ⟨p⟩ =>
      ⟨P.act p ((a Y).v (𝟙 _) p), by simp [Hatch.affine, ha]⟩
  }
  choose s hs hu using fun X => P.sheafy.patch (t X)
  refine ⟨s, fun _ Y f => hu _ _ ?_⟩
  intro Z g p hp
  rw [← P.res_comp]
  exact hs Y (g ≫ f) p hp

def Vest.Hom.Splits {M N : Vest D} (p : M.Hom N) : Prop :=
  ∃ s : N.Hom M, ∀ X z, p.app X (s.app X z) = z

theorem point_of_split (sp : (aug P).Splits) : P.toPre.Glob := by
  obtain ⟨s, hs⟩ := sp
  refine affine_point P (fun X => s.app X (ULift.up 1)) ?_ ?_
  · intro X Y f
    exact s.natural f (ULift.up 1)
  · exact fun X => congrArg ULift.down (hs X (ULift.up 1))

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
