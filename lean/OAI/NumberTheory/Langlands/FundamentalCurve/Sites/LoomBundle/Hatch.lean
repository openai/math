module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Vest

/-!
# Adjoining an affine fiber to a bundle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory Pre

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}
variable {M N : Vest D} {ι : Type}

/-- Additive sheaf torsor. -/
structure Raffia (M : Vest D) extends Pre.{1} D where
  sheafy : toPre.Sheafy
  act {X : D.Test} : obj X → M.obj X → obj X
  act_zero {X : D.Test} (p : obj X) : act p 0 = p
  act_add {X : D.Test} (p : obj X) (z w) : act p (z+w) = act (act p z) w
  natural {X Y : D.Test} (f : X ⟶ Y) (p : obj Y) (z) :
    res f (act p z) = act (res f p) (M.res f z)
  regular {X : D.Test} (p : obj X) : Function.Bijective (act p)
  inhabitedLocally (X : D.Test) : Locally X fun Y _ => Nonempty (obj Y)

def Pre.Glob (F : Pre D) : Prop :=
  ∃ s : ∀ X, F.obj X, ∀ ⦃X Y⦄ (f : X ⟶ Y), F.res f (s Y) = s X

/-- H¹ vanishes (torsor definition). -/
def Vest.Vanish (M : Vest D) : Prop :=
  ∀ P : Raffia M, P.toPre.Glob

def Vest.resHom (M : Vest D) (f : X ⟶ Y) : M.obj Y →+ M.obj X where
  toFun := M.res f
  map_add' := M.res_add f
  map_zero' := by simpa using (M.res_add f 0 0).symm

@[simp] theorem Vest.res_zero (M : Vest D) (f : X ⟶ Y) : M.res f 0 = 0 :=
  (M.resHom f).map_zero

@[simp] theorem Vest.res_neg (M : Vest D) (f : X ⟶ Y) (v) : M.res f (-v) = -M.res f v :=
  (M.resHom f).map_neg v

@[simp] theorem Vest.res_sub (M : Vest D) (f : X ⟶ Y) (u v) :
    M.res f (u-v) = M.res f u - M.res f v :=
  (M.resHom f).map_sub u v

def restr (f : X ⟶ Y) : Scalar Y →+* Scalar X :=
  (ContinuousMap.compRightAlgHom ℂ ℂ (locMap f)).toRingHom

@[simp] theorem restr_id (c : Scalar X) : restr (𝟙 X) c = c := by
  change c.comp _ = c
  rw [locMap_id]; rfl

@[simp] theorem restr_comp (f : X ⟶ Y) (g : Y ⟶ Z) (c) :
    restr (f ≫ g) c = restr f (restr g c) := by
  change c.comp _ = _
  rw [locMap_comp]; rfl

@[local simp] theorem by_restr (f : X ⟶ Y) (c : Scalar Y) :
    c.comp (locMap f) = restr f c := rfl

variable {P : Raffia M}

/-- Extension of [ℂ] by M. Affine combination, encoded by
its value in M relative to each possible origin. -/
structure Hatch (P : Raffia M) (X : D.Test) where
  c : Scalar X
  v {Y : D.Test} (f : Y ⟶ X) : P.obj Y → M.obj Y
  natural {Y Z : D.Test} (f : Y ⟶ X) (g : Z ⟶ Y) (p) :
    M.res g (v f p) = v (g ≫ f) (P.res g p)
  affine {Y : D.Test} (f : Y ⟶ X) (p z) :
    v f (P.act p z) = v f p - restr f c • z

namespace Hatch

theorem ext {a b : Hatch P X} (h : a.c = b.c)
    (hv : ∀ ⦃Y⦄ (f : Y ⟶ X) p, a.v f p = b.v f p) : a = b := by
  cases a; cases b
  congr
  funext; apply hv

instance : Zero (Hatch P X) where
  zero := ⟨0, fun _ _ => 0, by intros; simp,
    by intro Y f p z; rw [map_zero, zero_smul (Scalar Y) z, sub_zero]⟩

instance : Add (Hatch P X) where
  add a b := ⟨a.c + b.c, fun f p => a.v f p + b.v f p,
    by intros; simp [natural],
    by intros; simp [affine, add_smul, sub_add_sub_comm]⟩

instance : Neg (Hatch P X) where
  neg a := ⟨-a.c, fun f p => -a.v f p,
    by intros; simp [natural],
    by intros; simp [affine, neg_smul, sub_eq_add_neg, add_comm]⟩

instance : AddCommGroup (Hatch P X) where
  zero_add _ := ext (zero_add _) fun _ _ _ => zero_add _
  add_zero _ := ext (add_zero _) fun _ _ _ => add_zero _
  add_assoc _ _ _ := ext (add_assoc ..) fun _ _ _ => add_assoc ..
  add_comm _ _ := ext (add_comm ..) fun _ _ _ => add_comm ..
  neg_add_cancel _ := ext (neg_add_cancel _) fun _ _ _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : SMul (Scalar X) (Hatch P X) where
  smul c a := ⟨c • a.c, fun f p => restr f c • a.v f p,
    by intros; simp [natural],
    by intros; simp [affine, smul_sub, smul_eq_mul, mul_smul]⟩

@[simp] theorem v_smul (c : Scalar X) (a : Hatch P X) (f : Y ⟶ X) (p) :
    (c • a).v f p = restr f c • a.v f p := rfl

instance : Module (Scalar X) (Hatch P X) where
  smul_zero d := ext (mul_zero d) fun Y f _ => (smul_zero (restr f d) : _ = (0 : M.obj Y))
  smul_add d a b := ext (smul_add d a.c b.c) fun _ f p =>
    smul_add (restr f d) (a.v f p) (b.v f p)
  one_smul a := ext (one_smul (Scalar X) a.c) fun _ _ _ => by rw [v_smul, map_one, one_smul]
  zero_smul a := ext (zero_smul (Scalar X) a.c) fun Y f p => by
    rw [v_smul, map_zero]; exact zero_smul (Scalar Y) (a.v f p)
  mul_smul b d a := ext (mul_smul b d a.c) fun _ _ _ => by rw [v_smul, map_mul, mul_smul]; rfl
  add_smul b d a := ext (add_smul b d a.c) fun _ _ _ => by rw [v_smul, map_add, add_smul]; rfl

def res (g : Y ⟶ X) (a : Hatch P X) : Hatch P Y :=
  ⟨restr g a.c, fun f => a.v (f ≫ g),
    by intros; rw [a.natural, Category.assoc],
    by intros; rw [a.affine, restr_comp]⟩

theorem v_res (g : Y ⟶ X) (a : Hatch P X) (f : Z ⟶ Y) (p) :
    (res g a).v f p = a.v (f ≫ g) p := rfl

def op (a : Hatch P X) : Op (.id D) P.toPre M.pre X :=
  ⟨a.v, fun g f p => a.natural f g p⟩

end Hatch

def cone (P : Raffia M) : Vest D where
  obj := Hatch P
  res := Hatch.res
  res_id _ := Hatch.ext (restr_id _) fun _ _ _ => by rw [Hatch.v_res, Category.comp_id]
  res_comp _ _ _ := Hatch.ext (restr_comp ..) fun _ _ _ => by simp [Hatch.v_res]
  res_add _ _ _ := Hatch.ext rfl fun _ _ _ => rfl
  res_smul f c a := Hatch.ext rfl fun _ _ _ => by
    rw [by_restr, Hatch.v_res, Hatch.v_smul, restr_comp]; rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem op_aff {a : Hatch P Y} {c : Scalar X} {v : Op (.id D) P.toPre M.pre X}
    {f : Y ⟶ X} (hc : restr f c = a.c)
    (hv : (box (.id D) P.toPre M.pre).res f v = a.op) (p z) :
    v.run f (P.act p z) = (show M.obj Y from v.run f p) - restr f c • z := by
  have e : v.run f = a.v (𝟙 _) := by
    have e' : v.run (𝟙 _ ≫ f) = a.v (𝟙 _) :=
      congrArg (fun u => Op.run u (𝟙 _)) hv
    rwa [Category.id_comp] at e'
  rw [e, hc, a.affine, restr_id]

theorem cone_sheafy [IsSite D] (h : M.pre.Sheafy) : (cone P).pre.Sheafy := by
  refine inside (bare_sheafy (M := ℂ)) (box_sheafy (.id D) P.toPre h)
    (fun _ => Hatch.c) (fun _ => Hatch.op)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ hc hv => Hatch.ext hc fun _ f p =>
      congrArg (fun u : Op (.id D) P.toPre M.pre _ => Op.run u f p) hv) ?_
  intro X c v hl
  refine ⟨⟨c, Op.run v, fun f g => Op.natural v g f, ?_⟩, rfl, rfl⟩
  intro Y f p z
  refine h.ext ((hl.pull f).mono fun Z g ⟨a, hc, hv⟩ => ?_)
  have nat (q) : M.res g (Op.run v f q) = Op.run v (g ≫ f) (P.res g q) := Op.natural v g f q
  change M.res g _ = M.res g _
  erw [nat, P.natural, M.res_sub, nat, M.res_smul, by_restr, ← restr_comp]
  exact op_aff hc hv ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
