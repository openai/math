module

public import OAI.NumberTheory.Transcendence.Geo.Cx.BackSemi
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Bisimplicial

/-!
# Total complex of a bisimplicial abelian group

Direct-sum API `cell`, `pr`, `lift`, `fill`. Cellwise description of the
differential. Transposition.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.SC
open Cx Cx.BackTower

universe u

variable {a b n : ℕ} {i j : ℤ}
  {A : Type*} [AddCommGroup A]

section
variable (X : SimplicialObject AddCommGrpCat)

def placeLift (f : ∀ {n : ℕ}, -(n:ℤ)=i → (A →+ X _⦋n⦌)) :
    A →+ (simpCx X).E i :=
  if h : i ≤ 0 then
    (place X (n := (-i).toNat) (by omega)).toAddMonoidHom.comp (f (by omega))
  else 0

lemma placeLift_eq (f : ∀ {n : ℕ}, -(n:ℤ)=i → (A →+ X _⦋n⦌))
    (h : -(n:ℤ)=i) (x : A) :
    placeLift X f x = place X h (f h x) := by
  obtain rfl : n = (-i).toNat := by omega
  rw [placeLift, dite_eq_left (by omega)]
  rfl

lemma reindex_place (e : i=j) (h : -(n:ℤ)=i) (x : X _⦋n⦌) :
    (simpCx X).reindex e (place X h x) = place X (h.trans e) x := by subst j; rfl
end

namespace Bi
variable (X : Bi AddCommGrpCat.{u})

@[implicit_reducible] def faces : BackSemi (fun a => simpCx (X.row a)) where
  face i := simpMap (X.rows.δ i)
  face_face h := by rw [← simpMap_comp, ← simpMap_comp, SimplicialObject.δ_comp_δ _ h]

abbrev tower := X.faces.tower
abbrev total := X.tower.tot

lemma total_isLE : X.total.IsLE 0 := isLE_tot (fun _ => simpCx_isLE _)

lemma face_place (k : Fin (a+2)) (h : -(b:ℤ)=i) (x : X.obj (ij (a+1) b)) :
    (X.faces.face k).f i (place (X.row (a+1)) h x) =
      place (X.row a) h (X.pull (SimplexCategory.δ k) (𝟙 _) x) :=
  simpMap_place (X.rows.δ k) h x

lemma hd_place (h : -(b:ℤ)=i) (x : X.obj (ij (a+1) b)) :
    (X.tower.d a).f i (place (X.row (a+1)) h x) = place (X.row a) h (X.hb x) := by
  simp [tower, BackSemi.d, face_place, hb_apply]

def cell (h : -((a+b:ℕ):ℤ)=i) : X.obj (ij a b) →+ X.total.E i :=
  (X.tower.entry a rfl).comp (place (X.row a) (by bomega)).toAddMonoidHom

def pr (h : -((a+b:ℕ):ℤ)=i) : X.total.E i →+ X.obj (ij a b) :=
  (place (X.row a) (by bomega)).symm.toAddMonoidHom.comp (BackTower.eval a)


lemma entry_place (e : j = bdeg i a) (h : -(b:ℤ)=j) (x : X.obj (ij a b)) :
    X.tower.entry a e (place (X.row a) h x) = X.cell (by bomega) x := by subst j; rfl

lemma eval_eq (h : -((a+b:ℕ):ℤ)=i) (x : X.total.E i) :
    BackTower.eval a x = place (X.row a) (by bomega) (X.pr h x) :=
  (AddEquiv.apply_symm_apply _ _).symm

lemma cell_eq (h : -((a+b:ℕ):ℤ)=i) (x : X.obj (ij a b)) :
    X.cell h x = X.tower.entry a rfl (place (X.row a) (by bomega) x) := rfl

lemma pr_eq {h : -((a+b:ℕ):ℤ)=i} {x : X.total.E i} {y : X.obj (ij a b)}
    (e : BackTower.eval a x = place (X.row a) (by bomega) y) : X.pr h x = y :=
  (place (X.row a) (i := bdeg i a) (by bomega)).injective ((X.eval_eq h _).symm.trans e)

lemma pr_cell (h : -((a+b:ℕ):ℤ)=i) (x : X.obj (ij a b)) :
    X.pr h (X.cell h x) = x := X.pr_eq (by rw [cell_eq, eval_entry]; rfl)

lemma pr_cell_ne {a' b'} (h : -((a+b:ℕ):ℤ)=i) (h' : -((a'+b':ℕ):ℤ)=i)
    (hne : a ≠ a') (x : X.obj (ij a' b')) :
    X.pr h (X.cell h' x) = 0 := X.pr_eq (by rw [cell_eq, eval_entry_ne hne]; exact (map_zero _).symm)

lemma pr_ext {x y : X.total.E i}
    (e : ∀ {a b : ℕ} (h : -((a+b:ℕ):ℤ)=i), X.pr h x = X.pr h y) : x = y := by
  apply tot_ext
  intro a
  rcases neg_nat_or_pos (bdeg i a) with ⟨b,hb⟩|h
  · have h : -((a+b:ℕ):ℤ)=i := by bomega
    rw [X.eval_eq h, X.eval_eq h, e]
  · exact (simpCx_isLE _ _ h).allEq ..

variable {X} in
@[elab_as_elim]
lemma cell_induction {P : X.total.E i → Prop} (x : X.total.E i)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (cell : ∀ {a b : ℕ} (h : -((a+b:ℕ):ℤ)=i) y, P (X.cell h y)) : P x := by
  refine BackTower.induction x zero ?_ add
  intro a y
  rcases neg_nat_or_pos (bdeg i a) with ⟨b,hb⟩|h
  · obtain ⟨z,rfl⟩ := (place (X.row a) hb).surjective y
    rw [entry_place]
    exact cell ..
  · rw [(simpCx_isLE _ _ h).allEq y 0, map_zero]; exact zero


lemma cell_ext {B : Cx} {f g : X.total ⟶ₖ B}
    (e : ∀ {a b} (x : X.obj (ij a b)), f.f _ (X.cell rfl x) = g.f _ (X.cell rfl x)) : f = g := by
  apply Cx.Hom.ext
  intro i x
  induction x using cell_induction with
  | zero => simp
  | add => rw [map_add, map_add]; congr 1
  | cell => subst i; exact e _

def lift (f : ∀ {a b : ℕ}, -((a+b:ℕ):ℤ)=i → (X.obj (ij a b) →+ A)) :
    X.total.E i →+ A :=
  X.tower.liftAdd (fun a => placeDesc (X.row a) fun _ => f (by bomega))

lemma lift_cell (f : ∀ {a b : ℕ}, -((a+b:ℕ):ℤ)=i → (X.obj (ij a b) →+ A))
    (h : -((a+b:ℕ):ℤ)=i) (x : X.obj (ij a b)) :
    X.lift f (X.cell h x) = f h x := by
  rw [cell_eq, lift, liftAdd_entry, reindex_place, placeDesc_place]

def fill (f : ∀ {a b : ℕ}, -((a+b:ℕ):ℤ)=i → (A →+ X.obj (ij a b))) :
    A →+ X.total.E i :=
  X.tower.packAdd (fun a => placeLift (X.row a) fun _ => f (by bomega)) (by
    intro x
    filter_upwards [Filter.eventually_gt_atTop (-i).toNat] with a ha
    exact (simpCx_isLE _ (bdeg i a) (by bomega)).allEq ..)


lemma pr_fill (f : ∀ {a b : ℕ}, -((a+b:ℕ):ℤ)=i → (A →+ X.obj (ij a b)))
    (h : -((a+b:ℕ):ℤ)=i) (x : A) :
    X.pr h (X.fill f x) = f h x := by
  apply X.pr_eq
  rw [fill, eval_packAdd]
  exact placeLift_eq ..

lemma vd_place (e : i+1=j) (h : -((b+1:ℕ):ℤ)=i) (x : X.obj (ij a (b+1))) :
    (simpCx (X.row a)).d e (place (X.row a) h x) =
      place (X.row a) (by omega) (X.vb x) := d_place ..

lemma pr_d (e : i+1=j) (h : -((a+b:ℕ):ℤ)=j) (x : X.total.E i) :
    X.pr h (X.total.d e x) =
      X.hb (X.pr (by omega) x) + sign a • X.vb (X.pr (by omega) x) := by
  apply X.pr_eq
  rw [eval_d, X.eval_eq (a := a+1) (b := b) (by omega), hd_place, reindex_place,
    X.eval_eq (a := a) (b := b+1) (by omega), vd_place]
  erw [map_add, map_zsmul]


lemma d_cell (e : i+1=j) (h : -((a+1+(b+1):ℕ):ℤ)=i)
    (x : X.obj (ij (a+1) (b+1))) :
    X.total.d e (X.cell h x) =
      X.cell (by omega) (X.hb x) + sign ((a+1:ℕ):ℤ) • X.cell (by omega) (X.vb x) := by
  rw [cell_eq, tot_d, AddMonoidHom.add_apply, hor_entry_succ, ver_entry, hd_place,
    vd_place, entry_place, entry_place]

lemma d_cell_left (e : i+1=j) (h : -((0+(b+1):ℕ):ℤ)=i) (x : X.obj (ij 0 (b+1))) :
    X.total.d e (X.cell h x) = X.cell (by omega) (X.vb x) := by
  rw [cell_eq, d_entry_zero, vd_place, entry_place]

lemma d_cell_right (e : i+1=j) (h : -((a+1+0:ℕ):ℤ)=i) (x : X.obj (ij (a+1) 0)) :
    X.total.d e (X.cell h x) = X.cell (by omega) (X.hb x) := by
  rw [cell_eq, d_entry_succ, hd_place, entry_place]
  have := simpCx_isLE (X.row (a+1)) (bdeg j (a+1)) (by bomega)
  rw [Subsingleton.elim ((simpCx _).d _ _) 0, map_zero, smul_zero, sub_zero]

section
variable {X} {Y Z : Bi AddCommGrpCat.{u}}

@[implicit_reducible] def towerMap (f : X ⟶ Y) : X.tower.Hom Y.tower :=
  X.faces.hom Y.faces (fun a => simpMap (rowMap f a)) fun _ =>
    (simpMap_comp _ _).symm.trans
      ((congrArg simpMap ((rowsMap f).naturality _).symm).trans (simpMap_comp _ _))


lemma towerMap_app (f : X ⟶ Y) (a) : (towerMap f).app a = simpMap (rowMap f a) := rfl

abbrev tmap (f : X ⟶ Y) : X.total ⟶ₖ Y.total := (towerMap f).tot

lemma tmap_cell (f : X ⟶ Y) (h : -((a+b:ℕ):ℤ)=i) (x : X.obj (ij a b)) :
    (tmap f).f i (X.cell h x) = Y.cell h (f.app _ x) := by
  rw [cell_eq, tmap, Hom.tot_entry, towerMap_app, simpMap_place, entry_place]
  rfl

lemma pr_tmap (f : X ⟶ Y) (h : -((a+b:ℕ):ℤ)=i) (x : X.total.E i) :
    Y.pr h ((tmap f).f i x) = f.app _ (X.pr h x) := by
  apply Y.pr_eq
  rw [tmap, Hom.eval_tot, X.eval_eq h, towerMap_app, simpMap_place]
  rfl

lemma tmap_id : tmap (𝟙 X) = Cx.Hom.id _ := X.cell_ext fun _ => (tmap_cell ..)

lemma tmap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    tmap (f ≫ g) = (tmap g).comp (tmap f) := X.cell_ext fun _ => by
      rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, tmap_cell, tmap_cell, tmap_cell]
      rfl

end

@[implicit_reducible] def totalF : Bi AddCommGrpCat.{u} ⥤ Cx where
  obj X := X.total
  map f := tmap f
  map_id _ := tmap_id
  map_comp := tmap_comp

/-! ## Transposition -/

def trans (i : ℤ) : X.total.E i →+ X.swap.total.E i :=
  X.swap.fill fun {b a} _ =>
    show _ →+ X.obj (ij a b) from sign (a*b) • X.pr (by omega)

lemma pr_trans (h : -((b+a:ℕ):ℤ)=i) (x : X.total.E i) :
    X.swap.pr h (X.trans i x) = (sign (a*b) • X.pr (a := a) (b := b) (by omega) x : X.obj _) := by
  rw [trans, pr_fill]; rfl

def transpose : X.total ⟶ₖ X.swap.total where
  f := X.trans
  comm _ _ := by
    apply X.swap.pr_ext
    intro b a h
    rw [pr_d, pr_trans, pr_trans, pr_trans, pr_d]
    erw [map_zsmul, map_zsmul]
    rw [smul_add, add_comm]
    congr 1
    · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_ * _),
        sign_add, mul_smul, sign_smul_sign_smul]
      rfl
    · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, sign_add, mul_smul]
      rfl

lemma pr_transpose (h : -((b+a:ℕ):ℤ)=i) (x : X.total.E i) :
    X.swap.pr h (X.transpose.f i x) = (sign (a*b) • X.pr (a := a) (b := b) (by omega) x : X.obj _) :=
  pr_trans ..

def transposeBack : X.swap.total ⟶ₖ X.total := X.swap.transpose

lemma pr_transposeBack (h : -((a+b:ℕ):ℤ)=i) (x : X.swap.total.E i) :
    X.pr h (X.transposeBack.f i x) =
      sign (b*a) • (show X.obj (ij a b) from X.swap.pr (a := b) (b := a) (by omega) x) :=
  X.swap.pr_transpose ..

lemma transpose_sq : X.transposeBack.comp X.transpose = Cx.Hom.id _ := by
  refine Cx.Hom.ext fun i x => X.pr_ext fun {a b} h => ?_
  rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, pr_transposeBack, pr_transpose,
    mul_comm, sign_smul_sign_smul]
  rfl

variable {X} {Y : Bi AddCommGrpCat.{u}}

lemma transpose_natural (f : X ⟶ Y) :
    Y.transpose.comp (tmap f) = (tmap (swapMap f)).comp X.transpose := by
  refine Cx.Hom.ext fun i x => Y.swap.pr_ext fun h => ?_
  rw [Cx.Hom.comp_f, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    pr_transpose, pr_tmap, pr_tmap, pr_transpose, ← map_zsmul]
  rfl

lemma transposeBack_natural (f : X ⟶ Y) :
    Y.transposeBack.comp (tmap (swapMap f)) = (tmap f).comp X.transposeBack :=
  transpose_natural (swapMap f)

end Bi
end OAI.NumberTheory.Transcendence.SC
