module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.BiTotal
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Normalization

/-!
# Eilenberg–Zilber

The diagonal and total complexes of a bisimplicial abelian group are
naturally homotopy equivalent. We use explicit shuffle `ez` and
Alexander–Whitney `aw` maps. One homotopy is by acyclic models,
one by the normalization operator.
-/

noncomputable section
open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.SC.Bi
open Cx
universe u

variable (X : Bi AddCommGrpCat.{u}) {Y : Bi AddCommGrpCat.{u}}
  {a b n : ℕ} {i : ℤ}

def shuffleTotal (i : ℤ) : X.total.E i →+ X.diagCx.E i :=
  X.lift (fun h => (X.dplace h).toAddMonoidHom.comp (X.shuffle rfl))

lemma shuffleTotal_cell (h : -((a+b:ℕ):ℤ)=i) (e : a+b=n) (x : X.obj (ij a b)) :
    X.shuffleTotal i (X.cell h x) = X.dplace (by omega) (X.shuffle e x) := by
  subst n
  rw [shuffleTotal, lift_cell]; rfl

public section

def ez : X.total ⟶ₖ X.diagCx where
  f := X.shuffleTotal
  comm g x := by
    induction x using cell_induction with
    | zero => simp
    | add => simp [*]
    | @cell a b h x =>
      cases a <;> cases b
      · exact (simpCx_isLE _ _ (by omega)).allEq ..
      · rw [shuffleTotal_cell _ _ (Nat.zero_add _), d_dplace, db_shuffle_left,
          d_cell_left, shuffleTotal_cell _ _ (Nat.zero_add _)]
      · rw [shuffleTotal_cell _ _ (Nat.add_zero _), d_dplace, db_shuffle_right,
          d_cell_right, shuffleTotal_cell _ _ (Nat.add_zero _)]
      · rename_i p q
        have e : p+(q+1) = p+1+q := by omega
        rw [shuffleTotal_cell _ _ (Nat.add_assoc _ _ _).symm, d_dplace,
          db_shuffle, d_cell, map_add, map_zsmul, map_add, map_zsmul,
          shuffleTotal_cell _ _ e, shuffleTotal_cell _ _ rfl]

lemma ez_cell (h : -((a+b:ℕ):ℤ)=i) (e : a+b=n) (x : X.obj (ij a b)) :
    X.ez.f i (X.cell h x) = X.dplace (by omega) (X.shuffle e x) :=
  X.shuffleTotal_cell h e x

variable {X} in
lemma ez_natural (f : X ⟶ Y) :
    Y.ez.comp (tmap f) = (dmap f).comp X.ez := by
  apply X.cell_ext
  intro a b x
  rw [Hom.comp_f, Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    tmap_cell, ez_cell _ _ rfl, ez_cell _ _ rfl, dmap_dplace, app_shuffle]

@[expose] def ezF : totalF ⟶ diagF where
  app X := X.ez
  naturality _ _ := ez_natural

end

def cuts (h : -(n:ℤ)=i) : X.obj (ij n n) →+ X.total.E i :=
  X.fill (fun _ => X.cut (by omega))

lemma pr_cuts (h : -(n:ℤ)=i) (e : -((a+b:ℕ):ℤ)=i) (x : X.obj (ij n n)) :
    X.pr e (X.cuts h x) = X.cut (by omega) x := by
  rw [cuts, pr_fill]

public section

def aw : X.diagCx ⟶ₖ X.total :=
  simpDesc _ X.cuts (fun _ => (X.total_isLE _ (by decide)).allEq ..) (by
    intro n x
    apply X.pr_ext
    intro a b h
    erw [pr_d, pr_cuts, pr_cuts, pr_cuts]
    exact (X.cut_db (by omega) x).symm)

lemma aw_dplace (h : -(n:ℤ)=i) (e : -((a+b:ℕ):ℤ)=i) (x : X.obj (ij n n)) :
    X.pr e (X.aw.f i (X.dplace h x)) = X.cut (by omega) x := by
  rw [aw, dplace]
  erw [simpDesc_place, pr_cuts]

lemma dplace_ext {A : Cx} {f g : X.diagCx ⟶ₖ A}
    (h : ∀ n (x : X.obj (ij n n)),
      f.f _ (X.dplace rfl x) = g.f _ (X.dplace rfl x)) : f = g :=
  simp_ext X.diag h

variable {X} in
lemma aw_natural (f : X ⟶ Y) :
    Y.aw.comp (dmap f) = (tmap f).comp X.aw := by
  refine X.dplace_ext fun n x => Y.pr_ext fun h => ?_
  rw [Hom.comp_f, Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    dmap_dplace, aw_dplace, pr_tmap, aw_dplace, app_cut]

@[expose] def awF : diagF ⟶ totalF where
  app X := X.aw
  naturality _ _ := aw_natural

lemma ez_aw_zero (z : X.diagCx.E 0) : X.ez.f 0 (X.aw.f 0 z) = z := by
  have h : -((0:ℕ):ℤ) = 0 := rfl
  obtain ⟨x,rfl⟩ := (X.dplace h).surjective z
  have : X.aw.f 0 (X.dplace h x) = X.cell (by decide) x := by
    apply X.pr_ext
    intro a b e
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rw [pr_cell, aw_dplace, cut_zero]
  rw [this, ez_cell _ _ (Nat.zero_add 0), shuffle_zero]

-- Keep homotopy bodies opaque to avoid costly defeq reductions.
/-- The shuffle after Alexander-Whitney is naturally homotopic to the identity. -/
opaque ezAwF : HomotopyF (awF ≫ ezF) (𝟙 _) :=
  (diag_homotopic _ _ (fun X => by
    change (X.ez.comp X.aw).H 0 = (Hom.id _).H 0
    refine H_ext fun x hx => ?_
    rw [Hom.H_cl _ hx, Hom.H_cl _ hx, Hom.comp_f, AddMonoidHom.comp_apply, ez_aw_zero]
    rfl)).some

end

/-! ## Normalization -/

open BackTower (ColHomotopy)

def normTower : X.tower.Hom X.tower :=
  X.faces.hom X.faces (fun a => normal (X.row a))
    (fun _ => (normal_nat _).symm)

def vn : X.total ⟶ₖ X.total := X.normTower.tot

lemma normTower_app (a) : X.normTower.app a = normal (X.row a) := rfl

def vcol : ColHomotopy X.normTower (.id _) :=
  X.faces.colHomotopy X.faces (fun a => normalHomotopy (X.row a))
    (fun _ _ x => normalHomotopy_nat _ x)

def vhomotopy : Cx.Homotopy X.vn (Hom.id _) :=
  X.vcol.tot.trans (.ofEq BackTower.Hom.tot_id)

lemma eval_vhomotopy (a) (x : X.total.E i) :
    BackTower.eval a (X.vhomotopy.s i x) =
      sign a • (simpCx (X.row a)).reindex (by unfold BackTower.bdeg; omega)
        ((normalHomotopy (X.row a)).s _ (BackTower.eval a x)) := by
  rw [vhomotopy, Cx.Homotopy.trans_s, Cx.Homotopy.ofEq_s, add_zero]
  rfl

variable {X} in
lemma vn_natural (f : X ⟶ Y) : Y.vn.comp (tmap f) = (tmap f).comp X.vn := by
  rw [vn, vn, tmap, ← BackTower.Hom.tot_comp, ← BackTower.Hom.tot_comp]
  refine congrArg BackTower.Hom.tot (BackTower.Hom.ext fun a => ?_)
  exact normal_nat (rowMap f a)

variable {X} in
lemma vhomotopy_natural (f : X ⟶ Y) (x : X.total.E i) :
    Y.vhomotopy.s i ((tmap f).f i x) = (tmap f).f _ (X.vhomotopy.s i x) := by
  refine BackTower.tot_ext fun a => ?_
  rw [eval_vhomotopy, tmap, BackTower.Hom.eval_tot, BackTower.Hom.eval_tot, eval_vhomotopy,
    towerMap_app, normalHomotopy_nat, map_zsmul, Hom.f_reindex]

def vnF : totalF ⟶ totalF where
  app X := X.vn
  naturality _ _ := vn_natural

def vhomotopyF : HomotopyF vnF (𝟙 _) where
  app X := X.vhomotopy
  naturality := fun f _ x => vhomotopy_natural f x

def swapF : Bi AddCommGrpCat ⥤ Bi AddCommGrpCat where
  obj X := X.swap
  map := swapMap
  map_id _ := rfl
  map_comp _ _ := rfl

def transposeF : totalF ⟶ swapF ⋙ totalF where
  app X := X.transpose
  naturality _ _ := transpose_natural

def transposeBackF : swapF ⋙ totalF ⟶ totalF where
  app X := X.transposeBack
  naturality _ _ := transposeBack_natural

def swappedV : HomotopyF (Functor.whiskerLeft swapF vnF) (𝟙 _) where
  app X := X.swap.vhomotopy
  naturality := fun f _ x => vhomotopy_natural (swapMap f) x

def hnF : totalF ⟶ totalF :=
  (transposeF ≫ Functor.whiskerLeft swapF vnF) ≫ transposeBackF

def hhomotopyF : HomotopyF hnF (𝟙 _) :=
  ((swappedV.pre transposeF).post transposeBackF).congr rfl
    (NatTrans.ext (funext fun X => X.transpose_sq))


def normF : totalF ⟶ totalF := vnF ≫ hnF

def normHomotopyF : HomotopyF normF (𝟙 _) :=
  (hhomotopyF.pre vnF).trans vhomotopyF

def vnAt : X.obj (ij a b) →+ X.obj (ij a b) :=
  normalAt (X.row a)

lemma pr_vn (h : -((a+b:ℕ):ℤ)=i) (x : X.total.E i) :
    X.pr h (X.vn.f i x) = X.vnAt (X.pr h x) := by
  apply X.pr_eq
  rw [vn, BackTower.Hom.eval_tot, normTower_app, X.eval_eq h, normal_place]
  rfl

def hnAt : X.obj (ij a b) →+ X.obj (ij a b) := X.swap.vnAt (a := b) (b := a)

def normAt : X.obj (ij a b) →+ X.obj (ij a b) :=
  X.hnAt.comp X.vnAt

def norm : X.total ⟶ₖ X.total := normF.app X

lemma pr_norm (h : -((a+b:ℕ):ℤ)=i) (x : X.total.E i) :
    X.pr h (X.norm.f i x) = X.normAt (X.pr h x) := by
  change X.pr h (X.transposeBack.f i (X.swap.vn.f i (X.transpose.f i (X.vn.f i x)))) = _
  rw [pr_transposeBack, pr_vn, pr_transpose, pr_vn, mul_comm]
  erw [map_zsmul, sign_smul_sign_smul]
  rfl

variable {p q : ℕ}

lemma vnAt_horizontal (α : ⦋p⦌ ⟶ ⦋a⦌) (x : X.obj (ij a b)) :
    X.vnAt (X.pull α (𝟙 _) x) = X.pull α (𝟙 _) (X.vnAt x) := by
  let f : X.row a ⟶ X.row p := X.rows.map α.op
  have e := Hom.congr_f (normal_nat f)
    (place (X.row a) (n := b) rfl x)
  rw [Hom.comp_f, Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    simpMap_place, normal_place, normal_place, simpMap_place] at e
  exact (place (X.row p) (n := b) rfl).injective e

lemma normAt_left (α : ⦋p⦌ ⟶ ⦋a⦌) (β : ⦋q⦌ ⟶ ⦋b⦌) (h : ¬ Mono α)
    (x : X.obj (ij a b)) :
    X.normAt (X.pull α β x) = 0 := by
  rw [normAt, AddMonoidHom.comp_apply,
    ← show X.pull α (𝟙 _) (X.pull (𝟙 _) β x) = X.pull α β x by simp [pull_pull],
    vnAt_horizontal]
  exact normalAt_degenerate (X.swap.row q) α h _


lemma normAt_right (α : ⦋p⦌ ⟶ ⦋a⦌) (β : ⦋q⦌ ⟶ ⦋b⦌) (h : ¬ Mono β)
    (x : X.obj (ij a b)) :
    X.normAt (X.pull α β x) = 0 := by
  have e : X.vnAt (X.pull α β x) = 0 := by
    rw [← show X.pull (𝟙 _) β (X.pull α (𝟙 _) x) = X.pull α β x by simp [pull_pull]]
    exact normalAt_degenerate (X.row p) β h _
  rw [normAt, AddMonoidHom.comp_apply, e, map_zero]

lemma normAt_cut_shuffle (h : a+b=n) (x : X.obj (ij a b)) :
    X.normAt (X.cut h (X.shuffle h x)) = X.normAt x := by
  simp only [shuffle_apply, cut, map_sh, pull_pull]
  exact (sh_cut h (fun α β => X.normAt (X.pull α β x)) (fun α β ne =>
    X.normAt_left α β (fun _ => ne (SimplexCategory.eq_id_of_mono α)) x)).trans (by rw [pull_id])


lemma normAt_cut_shuffle_ne (h : a+b=n) (e : p+q=n) (hne : p ≠ a)
    (x : X.obj (ij a b)) :
    X.normAt (X.cut e (X.shuffle h x)) = 0 := by
  simp only [shuffle_apply, cut, map_sh, pull_pull]
  exact sh_cut_ne h e (Ne.symm hne) (fun α β => X.normAt (X.pull α β x))
    (fun _ _ h => X.normAt_left _ _ h x) (fun _ _ h => X.normAt_right _ _ h x)

lemma norm_roundtrip : X.norm.comp (X.aw.comp X.ez) = X.norm := by
  apply X.cell_ext
  intro a b x
  apply X.pr_ext
  intro p q h
  rw [Hom.comp_f, Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    pr_norm, pr_norm, ez_cell _ _ rfl, aw_dplace]
  obtain rfl|hne := eq_or_ne p a
  · obtain rfl : q = b := by omega
    rw [normAt_cut_shuffle, pr_cell]
  · rw [pr_cell_ne _ _ _ hne, map_zero, normAt_cut_shuffle_ne _ _ _ hne]

lemma normF_roundtrip : (ezF ≫ awF) ≫ normF = normF :=
  NatTrans.ext (funext fun X => X.norm_roundtrip)

public section

/-- Alexander–Whitney after shuffle is naturally homotopic to the identity. -/
opaque awEzF : HomotopyF (ezF ≫ awF) (𝟙 _) :=
  ((normHomotopyF.symm.pre (ezF ≫ awF)).congr rfl normF_roundtrip).trans normHomotopyF

@[expose] def awEz : Cx.Homotopy (X.aw.comp X.ez) (Hom.id _) := awEzF.app X
@[expose] def ezAw : Cx.Homotopy (X.ez.comp X.aw) (Hom.id _) := ezAwF.app X


lemma aw_ez_H (x : X.total.H i) : X.aw.H i (X.ez.H i x) = x := by
  simpa using DFunLike.congr_fun (X.awEz.H_eq i) x

lemma ez_aw_H (x : X.diagCx.H i) : X.ez.H i (X.aw.H i x) = x := by
  simpa using DFunLike.congr_fun (X.ezAw.H_eq i) x

theorem ez_qiso : X.ez.Qiso := fun _ =>
  Function.bijective_iff_has_inverse.mpr ⟨X.aw.H _, X.aw_ez_H, X.ez_aw_H⟩

theorem aw_qiso : X.aw.Qiso := fun _ =>
  Function.bijective_iff_has_inverse.mpr ⟨X.ez.H _, X.ez_aw_H, X.aw_ez_H⟩

variable {X}

lemma awEz_natural (f : X ⟶ Y) (x : X.total.E i) :
    Y.awEz.s i ((tmap f).f i x) = (tmap f).f _ (X.awEz.s i x) :=
  awEzF.naturality f x

lemma ezAw_natural (f : X ⟶ Y) (x : X.diagCx.E i) :
    Y.ezAw.s i ((dmap f).f i x) = (dmap f).f _ (X.ezAw.s i x) :=
  ezAwF.naturality f x

lemma ez_qiso_iff (f : X ⟶ Y) : (dmap f).Qiso ↔ (tmap f).Qiso :=
  ⟨fun h => Y.ez_qiso.cancel_left (by rw [ez_natural]; exact h.comp X.ez_qiso),
    fun h => X.ez_qiso.cancel_right (by rw [← ez_natural]; exact Y.ez_qiso.comp h)⟩

end
end OAI.NumberTheory.Transcendence.SC.Bi
