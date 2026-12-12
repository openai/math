module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat
public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar

/-!
# A Cell from a finite diagram with face operators

`FaceData` has the shape of a finite Δ-complex: take its faces,
and put objects on them with maps in the inclusion direction.
It is also useful for truncated cosemisimplicial objects (corresponding
to one face of each dimension in the truncated range).

`D.cell` has degrees −k for k-faces, and differential given by
the alternating sum (starting with positive sign).

If we have a section of a simplicial-set realization (compatible
simplices), we get an evaluation on total cohomology in degree 0.

## API

* `D.cell`; its indices `D.Idx := Σ k, D.I k` and vertices
  `D.X i` (for the index ⟨k, i⟩). Degree `-(k:ℤ)`.
  Differential: `cell_d`, `d_zero`, `d_succ`. `sum_d` to sum a column.
* `D.Section F`, where `F` is a functor to simplicial sets.
  `s.evalH` on cohomology; `s.evalHL R` linear.
  Eval on cochains: `evalH_cl`, `eval_apply`.
  The sign in evaluation on each face is
  `weight k = (-1)^(k.choose 2)`.
  `evalH_post` for change of coefficients, `evalH_map` for changing `F`.
* `D.Hom E` yields a `cellHom` by specifying, for each
  face in E, a corresponding face in D and a map between their objects,
  with compatibilities. `evalH_pull`.
* Change of category: `D.map`, `mapIso`, `sectionEquiv`, `evalH_mapIso`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Betti Simplicial

universe v u
variable {C : Type u} [Category.{v} C]

structure FaceData (C : Type u) [Category.{v} C] where
  I : ℕ → Type
  [fintype : Fintype (Σ k, I k)]
  face {k} : I (k+1) → Fin (k+2) → I k
  face_face {k} (i : I (k+2)) {a b : Fin (k+2)} (h : a ≤ b) :
    face (face i a.castSucc) b = face (face i b.succ) a
  X {k} : I k → C
  δ {k} (i : I (k+1)) (a : Fin (k+2)) : X (face i a) ⟶ X i
  δ_δ {k} (i : I (k+2)) {a b : Fin (k+2)} (h : a ≤ b) :
    δ _ b ≫ δ i a.castSucc =
      eqToHom (congrArg X (face_face i h)) ≫ δ _ a ≫ δ i b.succ

namespace FaceData

open ZArrow FreeAbelianGroup

variable (D : FaceData C) {k : ℕ}

attribute [instance] fintype

abbrev Idx := Σ k, D.I k
abbrev obj (i : D.Idx) := D.X i.2

/-- A single matrix entry, placed in the row `(k, j)`. -/
def spot {Y : C} (i : D.Idx) (j : D.I k) (f : D.X j ⟶ Y) :
    D.obj i ⟶ℤ Y :=
  comp (delta D.obj i ⟨k, j⟩) (of f)

lemma spot_congr {Y : C} {i : D.Idx} {j j' : D.I k} {f : D.X j ⟶ Y} {g : D.X j' ⟶ Y}
    (hj : j = j') (h : f = eqToHom (congrArg D.X hj) ≫ g) :
    D.spot i j f = D.spot i j' g := by
  subst j'
  simp [h]

lemma spot_of_ne {Y : C} {i : D.Idx} {j : D.I k} (h : i ≠ ⟨k, j⟩)
    (f : D.X j ⟶ Y) : D.spot i j f = 0 := by simp [spot, h]

lemma spot_comp {Y Z : C} (i : D.Idx) (j : D.I k) (f : D.X j ⟶ Y) (g : Y ⟶ Z) :
    comp (D.spot i j f) (of g) = D.spot i j (f ≫ g) := by
  simp [spot, assoc]

def d (i : D.Idx) : (j : D.Idx) → D.obj i ⟶ℤ D.obj j
  | ⟨0, _⟩ => 0
  | ⟨_+1, j⟩ => altSum fun a => D.spot i (D.face j a) (D.δ j a)

@[simp] lemma d_zero (i : D.Idx) (j : D.I 0) : D.d i ⟨0, j⟩ = 0 := rfl

lemma d_succ (i : D.Idx) (j : D.I (k+1)) :
    D.d i ⟨_, j⟩ = altSum fun a => D.spot i (D.face j a) (D.δ j a) := rfl

lemma d_deg (i j : D.Idx) (h : i.1 + 1 ≠ j.1) : D.d i j = 0 := by
  obtain ⟨_|k, j⟩ := j
  · rfl
  rw [d_succ]
  have e (j : D.I k) : i ≠ ⟨k, j⟩ := by rintro rfl; exact h rfl
  simp [spot_of_ne D (e _)]

variable {M : Type*} [AddCommGroup M]

lemma sum_spot {Y : C} (g : ∀ i, (D.obj i ⟶ℤ Y) →+ M)
    (j : D.I k) (f : D.X j ⟶ Y) :
    ∑ i, g i (D.spot i j f) = g ⟨k, j⟩ (of f) := by
  rw [Fintype.sum_eq_single ⟨k, j⟩]
  · simp [spot]
  · exact fun i h => by rw [spot_of_ne D h, map_zero]

lemma sum_d (j : D.I (k+1)) (g : ∀ i, (D.obj i ⟶ℤ D.X j) →+ M) :
    ∑ i, g i (D.d i ⟨_, j⟩) =
      altSum fun a => g ⟨_, D.face j a⟩ (of (D.δ j a)) := by
  simp_rw [d_succ, map_altSum]
  rw [altSum]
  unfold altSum
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, sum_spot]

lemma d_succ_comp (i : D.Idx) (j : D.I (k+1)) {Y : C} (g : D.X j ⟶ Y) :
    comp (D.d i ⟨_, j⟩) (of g) = altSum fun a => D.spot i (D.face j a) (D.δ j a ≫ g) := by
  simp [d_succ, altSum, sum_comp, spot_comp]

lemma dd (i j : D.Idx) : ∑ t, comp (D.d i t) (D.d t j) = 0 := by
  obtain ⟨_|k, j⟩ := j
  · simp
  refine (D.sum_d j (fun t => compAdd (D.d i t))).trans ?_
  change altSum (fun a => comp _ _) = _
  cases k with
  | zero => simp
  | succ =>
    simp_rw [d_succ_comp]
    apply altSum_altSum
    intro a b h
    exact D.spot_congr (D.face_face j h) (D.δ_δ j h)

@[implicit_reducible] def cell : Cell C where
  ι := D.Idx
  deg i := -(i.1 : ℤ)
  X := D.obj
  d := D.d
  d_deg _ _ _ := D.d_deg _ _ (by omega)
  dd := D.dd

lemma cell_deg (i : D.Idx) : D.cell.deg i = -(i.1 : ℤ) := rfl
lemma cell_X (i : D.Idx) : D.cell.X i = D.obj i := rfl
lemma cell_d (i j : D.Idx) : D.cell.d i j = D.d i j := rfl

@[ext] structure Section (F : C ⥤ SSet.{0}) where
  atSimplex {k : ℕ} (i : D.I k) : (F.obj (D.X i)) _⦋k⦌
  compat {k : ℕ} (i : D.I (k+1)) (a : Fin (k+2)) :
    (F.map (D.δ i a)).app _ (atSimplex (D.face i a)) =
      (F.obj (D.X i)).δ a (atSimplex i)

/-- Sign in the cycle. -/
def weight (k : ℕ) : ℤ := (-1)^k.choose 2

lemma weight_succ (k : ℕ) : weight (k+1) = (-1)^k * weight k := by
  unfold weight
  rw [Nat.choose_succ_succ, pow_add, Nat.choose_one_right]

lemma weight_mul (k : ℕ) : weight k * weight k = 1 := by
  rw [weight, ← mul_pow]; simp

lemma weight_mul_sign (k : ℕ) :
    weight (k+1) * Cx.sign (-((k+1 : ℕ) : ℤ)) = -weight k := by
  rw [weight_succ, Cx.sign_neg, Cx.sign_natCast, pow_succ, mul_comm _ (weight k),
    mul_assoc, ← mul_assoc _ _ (-1), ← mul_pow]
  simp

namespace Section

variable {D} {F G : C ⥤ SSet.{0}} {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (s : D.Section F)

/-- Weighted evaluation on a single face. -/
def term (i : D.Idx) : ((SS.via F A).obj (Opposite.op (D.obj i))).E i.1 →+ A where
  toFun x := weight i.1 • SS.eval _ rfl x (s.atSimplex i.2)
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add]

lemma term_apply (i : D.Idx) (x : ((SS.via F A).obj (Opposite.op (D.obj i))).E i.1) :
    s.term i x = weight i.1 • SS.eval _ rfl x (s.atSimplex i.2) := rfl

def eval : (D.cell.coh (SS.via F A)).E 0 →+ A where
  toFun x := ∑ i : D.Idx, s.term i (x.val i _)
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

lemma eval_apply (x : (D.cell.coh (SS.via F A)).E 0) :
    s.eval x = ∑ i : D.Idx, weight i.1 • SS.eval _ rfl (x.val i i.1) (s.atSimplex i.2) := rfl

section
variable (x : (D.cell.coh (SS.via F A)).E (-1))

private def horiz (i j : D.Idx) : (D.obj i ⟶ℤ D.obj j) →+ A where
  toFun f := s.term i ((act (SS.via F A) f).f _ (x.val j _))
  map_zero' := by simp
  map_add' _ _ := by simp

private def vert (j : D.Idx) : A :=
  s.term j (Cx.sign (D.cell.deg j) •
    ((SS.via F A).obj _).d (sub_add_cancel _ _) (x.val j _))

private lemma horiz_face (j : D.I (k+1)) (a : Fin (k+2)) :
    s.horiz x ⟨_, D.face j a⟩ ⟨_, j⟩ (of (D.δ j a)) =
      weight k • SS.eval k rfl (x.val ⟨_, j⟩ k) ((F.obj (D.X j)).δ a (s.atSimplex j)) := by
  unfold horiz
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [act_of, ← s.compat]
  rfl

private lemma vert_succ (j : D.I (k+1)) :
    s.vert x ⟨_, j⟩ = -weight k • altSum (fun a =>
      SS.eval k rfl (x.val ⟨_, j⟩ k) ((F.obj (D.X j)).δ a (s.atSimplex j))) := by
  rw [vert, cell_deg, term_apply, map_zsmul, Pi.smul_apply, ← mul_smul]
  dsimp only
  rw [weight_mul_sign]
  have fix (i : ℤ) (h : i+1=((k+1:ℕ):ℤ)) :
      SS.eval (k+1) rfl (((SS.via F A).obj _).d h (x.val ⟨_, j⟩ i)) (s.atSimplex j) =
        altSum (fun a =>
          SS.eval k rfl (x.val ⟨_, j⟩ k) ((F.obj (D.X j)).δ a (s.atSimplex j))) := by
    obtain rfl : i = k := by omega
    rfl
  exact congrArg _ (fix _ _)

private lemma horiz_vert (j : D.Idx) :
    ∑ i, s.horiz x i j (D.d i j) = -s.vert x j := by
  obtain ⟨_|k, j⟩ := j
  · have hz : s.vert x ⟨0, j⟩ = 0 := by
      rw [vert]
      change s.term ⟨0, j⟩ (_ • 0) = (0 : A)
      rw [smul_zero, map_zero]
    simp [hz]
  rw [D.sum_d j (fun i => s.horiz x i ⟨_, j⟩), vert_succ, neg_smul, neg_neg]
  unfold altSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_comm (weight k)]
  exact congrArg _ (s.horiz_face x j a)

lemma eval_d :
    s.eval ((D.cell.coh (SS.via F A)).d (show (-1:ℤ)+1=0 by rfl) x) = 0 := by
  simp only [eval, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp only [Cell.val_d, map_add, map_sum]
  change ∑ i : D.Idx, ((∑ j : D.Idx, s.horiz x i j (D.d i j)) + s.vert x i) = 0
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp_rw [horiz_vert]
  simp

end

/-- Evaluation in total cohomology. -/
def evalH : (D.cell.coh (SS.via F A)).H 0 →+ A :=
  Cx.desc _ s.eval (fun _ _ _ _ => map_add ..) (by rintro _ ⟨x, rfl⟩; exact s.eval_d x)

@[simp] lemma evalH_cl {x : (D.cell.coh (SS.via F A)).E 0}
    (hx : (D.cell.coh (SS.via F A)).Cycle x) :
    s.evalH ((D.cell.coh (SS.via F A)).cl x) = s.eval x :=
  Cx.desc_cl _ _ _ hx

lemma eval_post (f : A →+ B) (x : (D.cell.coh (SS.via F A)).E 0) :
    s.eval ((D.cell.cohNat (SS.viaPost F f)).f 0 x) = f (s.eval x) := by
  rw [eval_apply, eval_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl

lemma evalH_post (f : A →+ B) (x : (D.cell.coh (SS.via F A)).H 0) :
    s.evalH ((D.cell.cohNat (SS.viaPost F f)).H 0 x) = f (s.evalH x) := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, evalH_cl _ (hx.map _), evalH_cl _ hx, eval_post]

section
variable {R : Type*} [Ring R] [Module R A]

lemma eval_smul (r : R) (x : (D.cell.coh (SS.via F A)).E 0) :
    s.eval (r • x) = r • s.eval x :=
  s.eval_post (DistribSMul.toAddMonoidHom A r) x

lemma evalH_smul (r : R) (x : (D.cell.coh (SS.via F A)).H 0) :
    s.evalH (r • x) = r • s.evalH x := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj x
  rw [← Cx.cl_smul _ hx, evalH_cl _ (hx.smul _), evalH_cl _ hx, eval_smul]

variable (R)

def evalHL : (D.cell.coh (SS.via F A)).H 0 →ₗ[R] A :=
  ⟨s.evalH.toAddHom, s.evalH_smul⟩

@[simp] lemma evalHL_apply (x : (D.cell.coh (SS.via F A)).H 0) :
    s.evalHL R x = s.evalH x := rfl

end

/-- Postcompose the section. -/
def map (f : F ⟶ G) : D.Section G where
  atSimplex i := (f.app _).app _ (s.atSimplex i)
  compat i a := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← f.naturality,
      NatTrans.comp_app, ConcreteCategory.comp_apply, s.compat]
    exact ConcreteCategory.congr_hom ((f.app _).naturality (SimplexCategory.δ a).op) _

lemma eval_map (f : F ⟶ G) (x : (D.cell.coh (SS.via G A)).E 0) :
    s.eval ((D.cell.cohNat (SS.viaPull A f)).f 0 x) = (s.map f).eval x := rfl

lemma evalH_map (f : F ⟶ G) (x : (D.cell.coh (SS.via G A)).H 0) :
    s.evalH ((D.cell.cohNat (SS.viaPull A f)).H 0 x) = (s.map f).evalH x := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, evalH_cl _ (hx.map _), evalH_cl _ hx, eval_map]

end Section

/-! ## Maps: contravariant on face index -/

structure Hom (E : FaceData C) where
  idx {k : ℕ} : E.I k → D.I k
  face_idx {k : ℕ} (j : E.I (k+1)) (a : Fin (k+2)) :
    idx (E.face j a) = D.face (idx j) a
  map {k : ℕ} (j : E.I k) : D.X (idx j) ⟶ E.X j
  comm {k : ℕ} (j : E.I (k+1)) (a : Fin (k+2)) :
    map (E.face j a) ≫ E.δ j a =
    eqToHom (congrArg D.X (face_idx j a)) ≫ D.δ (idx j) a ≫ map j

namespace Hom

variable {D} {E L : FaceData C} (f : D.Hom E)

def entry (i : D.Idx) (j : E.Idx) : D.obj i ⟶ℤ E.obj j :=
  D.spot i (f.idx j.2) (f.map j.2)

lemma sum_entry (j : E.Idx) (g : ∀ i, (D.obj i ⟶ℤ E.obj j) →+ M) :
    ∑ i, g i (f.entry i j) = g ⟨_, f.idx j.2⟩ (of (f.map j.2)) :=
  D.sum_spot _ _ _

def cellHom : D.cell ⟶ E.cell where
  f := f.entry
  f_deg i j h := by refine D.spot_of_ne ?_ _; rintro rfl; exact h rfl
  comm i j := by
    refine Eq.trans ?_ (f.sum_entry j (fun t => compAdd (D.d i t))).symm
    change ∑ t : E.Idx, comp (f.entry i t) (E.d t j) = comp _ _
    obtain ⟨_|k, j⟩ := j
    · simp
    refine (E.sum_d j (fun t => compAdd (f.entry i t))).trans ?_
    rw [d_succ_comp]
    apply congrArg altSum
    funext a
    exact (D.spot_comp ..).trans (D.spot_congr (f.face_idx j a) (f.comm j a))

lemma cellHom_f (i : D.Idx) (j : E.Idx) :
    f.cellHom.f i j = D.spot i (f.idx j.2) (f.map j.2) := rfl

lemma cellHom_trans (g : E.Hom L) (h : D.Hom L)
    (hi : ∀ k (j : L.I k), f.idx (g.idx j) = h.idx j)
    (hm : ∀ k (j : L.I k), f.map (g.idx j) ≫ g.map j =
      eqToHom (congrArg D.X (hi k j)) ≫ h.map j) :
    f.cellHom ≫ g.cellHom = h.cellHom :=
  Cell.Hom.ext fun i j =>
    (g.sum_entry j (fun t => compAdd (f.entry i t))).trans
      ((D.spot_comp ..).trans (D.spot_congr (hi _ _) (hm _ _)))

lemma cellHom_id (f : D.Hom D) (hi : ∀ k (j : D.I k), f.idx j = j)
    (hm : ∀ k (j : D.I k), f.map j = eqToHom (congrArg D.X (hi k j))) :
    f.cellHom = 𝟙 D.cell := by
  ext i j
  rw [cellHom_f, D.spot_congr (hi _ _) (g := 𝟙 _) (by rw [Category.comp_id, hm]), spot, comp_id]
  rfl

variable {F : C ⥤ SSet.{0}} (s : D.Section F) (t : E.Section F)

def Compatible : Prop :=
  ∀ k (j : E.I k), (F.map (f.map j)).app _ (s.atSimplex (f.idx j)) = t.atSimplex j

variable {A : Type} [AddCommGroup A]

lemma eval_pull (h : f.Compatible s t) (x : (E.cell.coh (SS.via F A)).E 0) :
    s.eval ((Cell.pull (SS.via F A) f.cellHom).f 0 x) = t.eval x := by
  let g (j : E.Idx) (i : D.Idx) : (D.obj i ⟶ℤ E.obj j) →+ A := {
    toFun := fun z => s.term i ((act (SS.via F A) z).f _ (x.val j _))
    map_zero' := by simp
    map_add' := by intros; simp }
  simp only [Section.eval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Cell.val_pull, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => (f.sum_entry j (g j)).trans ?_)
  simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [act_of, Section.term_apply, Section.term_apply, ← h _ j.snd]
  rfl

lemma evalH_pull (h : f.Compatible s t) (x : (E.cell.coh (SS.via F A)).H 0) :
    s.evalH ((Cell.pull (SS.via F A) f.cellHom).H 0 x) = t.evalH x := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, Section.evalH_cl _ (hx.map _), Section.evalH_cl _ hx]
  exact f.eval_pull s t h x

end Hom

/-! ## Change of category -/

variable {L : Type*} [Category* L] (F : C ⥤ L)

@[implicit_reducible] def map : FaceData L where
  I := D.I
  face := D.face
  face_face := D.face_face
  X i := F.obj (D.X i)
  δ i a := F.map (D.δ i a)
  δ_δ i a b h := by
    rw [← F.map_comp, D.δ_δ i h, F.map_comp, F.map_comp, eqToHom_map]

lemma map_d (i j : D.Idx) :
    mapZ F (D.d i j) = (D.map F).d i j := by
  obtain ⟨_|k, j⟩ := j
  · rw [d_zero, mapZ_zero, d_zero]
  rw [d_succ, d_succ]
  simp [altSum, spot, mapZ_sum]
  rfl

def mapIso : D.cell.map F ≅ (D.map F).cell :=
  Cell.sameIso _ (fun _ => rfl) (D.map_d F)

lemma mapIso_hom_f (i j : D.Idx) :
    (D.mapIso F).hom.f i j = delta (D.map F).obj i j := rfl

lemma mapIso_inv_f (i j : D.Idx) :
    (D.mapIso F).inv.f i j = delta (D.map F).obj i j := rfl

lemma val_pull_mapIso (Q : Lᵒᵖ ⥤ Cx) {n : ℤ}
    (x : ((D.map F).cell.coh Q).E n) (i : D.Idx) (q : ℤ) :
    ((Cell.pull Q (D.mapIso F).hom).f n x).val i q = x.val i q :=
  act_delta _ _ _ _ (fun j => x.val j q)

variable (P : L ⥤ SSet.{0})

def sectionEquiv : (D.map F).Section P ≃ D.Section (F ⋙ P) where
  toFun s := ⟨s.atSimplex, s.compat⟩
  invFun s := ⟨s.atSimplex, s.compat⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {A : Type} [AddCommGroup A]

lemma eval_mapIso (s : (D.map F).Section P)
    (x : ((D.map F).cell.coh (SS.via P A)).E 0) :
    (D.sectionEquiv F P s).eval
      ((D.cell.cohMapIso F (SS.via P A)).hom.f 0
        ((Cell.pull (SS.via P A) (D.mapIso F).hom).f 0 x)) = s.eval x := by
  rw [Section.eval_apply, Section.eval_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Cell.val_cohMapIso_hom, val_pull_mapIso]
  rfl

lemma evalH_mapIso (s : (D.map F).Section P)
    (x : ((D.map F).cell.coh (SS.via P A)).H 0) :
    (D.sectionEquiv F P s).evalH
      ((D.cell.cohMapIso F (SS.via P A)).hom.H 0
        ((Cell.pull (SS.via P A) (D.mapIso F).hom).H 0 x)) = s.evalH x := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, Cx.Hom.H_cl _ (hx.map _), Section.evalH_cl _ hx]
  exact (Section.evalH_cl _ ((hx.map _).map _)).trans (D.eval_mapIso F P s x)

end FaceData
end OAI.NumberTheory.Transcendence
