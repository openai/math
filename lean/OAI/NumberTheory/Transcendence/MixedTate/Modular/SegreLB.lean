module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreBMat
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreH
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Peel

/-!
# Variable-rank bundle category

Morphisms are split injections in the contravariantly varying category of
free modules; projectivization gives the tautological linear bundle functor.
We organize the PBF proof here as this also allows us later to use linear
bundles of varying rank in a **single** Cell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry PSpace Matrix MonoidalCategory

structure LB (k : Type) [Field k] where
  X : SchFT k
  idx : Type
  [fin : Fintype idx]
  [dec : DecidableEq idx]

attribute [instance] LB.fin LB.dec

variable {k : Type} [Field k]

namespace LB

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev funcs (X : SchFT k) := Γ(X.X, ⊤)

abbrev funMap {X Y : SchFT k} (f : X ⟶ Y) : funcs Y →+* funcs X :=
  f.hom.appTop.hom

structure Hom (A B : LB k) where
  base : A.X ⟶ B.X
  mat : Matrix B.idx A.idx (funcs A.X)
  inj : MatInj mat

variable {A B C : LB k}

lemma Hom.raw_ext {f g : Hom A B} (hb : f.base = g.base) (hm : f.mat = g.mat) :
    f = g := by
  cases f; cases g; congr

instance : Category (LB k) where
  Hom := Hom
  id _ := ⟨𝟙 _, 1, MatInj.one⟩
  comp f g :=
    ⟨f.base ≫ g.base, g.mat.map (funMap f.base) * f.mat,
      (g.inj.map _).mul f.inj⟩
  id_comp f := Hom.raw_ext (Category.id_comp _) (Matrix.mul_one f.mat)
  comp_id f := Hom.raw_ext (Category.comp_id _) (by simp)
  assoc f g h := Hom.raw_ext (Category.assoc ..) (by
    dsimp only
    rw [Matrix.map_mul, Matrix.mul_assoc]; rfl)

@[ext] lemma Hom.ext {f g : A ⟶ B} (hb : f.base = g.base) (hm : f.mat = g.mat) :
    f = g := Hom.raw_ext hb hm

@[simp] lemma id_base : (𝟙 A : A ⟶ A).base = 𝟙 _ := rfl
@[simp] lemma id_mat : (𝟙 A : A ⟶ A).mat = 1 := rfl
@[simp] lemma comp_base (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).base = f.base ≫ g.base := rfl
@[simp] lemma comp_mat (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).mat = g.mat.map (funMap f.base) * f.mat := rfl

@[simp] lemma funMap_id (X : SchFT k) : funMap (𝟙 X) = RingHom.id _ := rfl

variable (k) in
@[implicit_reducible]
def base : LB k ⥤ SchFT k where
  obj A := A.X
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma base_obj : (base k).obj A = A.X := rfl
@[simp] lemma base_map (f : A ⟶ B) : (base k).map f = f.base := rfl

variable (k ι) in
@[implicit_reducible]
def ofB : BMat k ι ⥤ LB k where
  obj A := ⟨A.base.toSFT, ι⟩
  map f := ⟨f.base.base, f.mat.val, MatInj.of_left _ f.mat.inv_val⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (k ι) in
lemma ofB_base : ofB k ι ⋙ base k = BMat.forget k ι ⋙ SmFT.forget k := rfl

variable (k ι) in
@[implicit_reducible]
def plain : SchFT k ⥤ LB k where
  obj X := ⟨X, ι⟩
  map f := ⟨f, 1, MatInj.one⟩
  map_id _ := rfl
  map_comp f g := Hom.ext rfl (by simp)

variable (k ι) in
lemma plain_base : plain k ι ⋙ base k = 𝟭 _ := rfl

variable {W V : SchFT k}

@[simp] lemma plain_obj_X : ((plain k ι).obj W).X = W := rfl
@[simp] lemma plain_obj_idx : ((plain k ι).obj W).idx = ι := rfl
@[simp] lemma plain_map_base (f : W ⟶ V) : ((plain k ι).map f).base = f := rfl
@[simp] lemma plain_map_mat (f : W ⟶ V) : ((plain k ι).map f).mat = (1 : Matrix ι ι (funcs W)) := rfl

def simple (f : A.X ⟶ B.X) (e : A.idx ↪ B.idx) : A ⟶ B :=
  ⟨f, embMat _ e, embMat_inj e⟩

@[simp] lemma simple_base (f : A.X ⟶ B.X) (e : A.idx ↪ B.idx) :
    (simple f e).base = f := rfl
@[simp] lemma simple_mat (f : A.X ⟶ B.X) (e : A.idx ↪ B.idx) :
    (simple f e).mat = embMat _ e := rfl

lemma simple_comp (f : A.X ⟶ B.X) (e : A.idx ↪ B.idx)
    (g : B.X ⟶ C.X) (d : B.idx ↪ C.idx) :
    simple f e ≫ simple g d = simple (f ≫ g) (e.trans d) :=
  Hom.ext rfl (by simp [map_embMat, embMat_trans])

variable (k) in
def plainEmb (e : ι ↪ κ) : plain k ι ⟶ plain k κ where
  app _ := simple (𝟙 _) e
  naturality _ _ f := Hom.ext (by simp) (by simp [map_embMat])

section

variable {R R' : Type} [Semiring R] [Semiring R'] {a b c d : Type}
variable (d) [DecidableEq d]

def grow (M : Matrix b a R) : Matrix (b ⊕ d) (a ⊕ d) R := fromBlocks M 0 0 1

lemma grow_one [DecidableEq a] : grow d (1 : Matrix a a R) = 1 := fromBlocks_one

lemma map_grow (M : Matrix b a R) (f : R →+* R') :
    (grow d M).map f = grow d (M.map f) := by simp [grow, fromBlocks_map]

variable [Fintype d]

lemma grow_mul [Fintype b] (N : Matrix c b R) (M : Matrix b a R) :
    grow d (N * M) = grow d N * grow d M := by
  simp [grow, fromBlocks_multiply]

lemma grow_inj [Fintype b] {M : Matrix b a R} (h : MatInj M) : MatInj (grow d M) := by
  classical
  obtain ⟨N,h⟩ := h
  exact MatInj.of_left (grow d N) (by rw [← grow_mul, h, grow_one])

lemma grow_inl [Fintype a] [Fintype b] (M : Matrix b a R) :
    grow d M * embMat R .inl = embMat R .inl * M := by
  classical
  rw [mul_embMat]
  apply Matrix.ext
  rintro (i|i) j <;> simp [grow, mul_apply, embMat_apply]

lemma grow_inr [Fintype a] (M : Matrix b a R) :
    grow d M * embMat R .inr = embMat R .inr := by
  classical
  rw [mul_embMat]
  apply Matrix.ext
  rintro (i|i) j <;> simp [grow, embMat_apply, Matrix.one_apply]

lemma grow_sumMap [Fintype a] [Fintype b] (M : Matrix b a R) (e : ι ↪ κ) :
    grow κ M * embMat R (.sumMap (.refl _) e) =
      embMat R (.sumMap (.refl _) e) * grow ι M := by
  classical
  have aux (c : Type) [DecidableEq c] : embMat R (.sumMap (.refl c) e) =
      fromBlocks 1 0 0 (embMat R e) := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> simp [embMat_apply, Matrix.one_apply]
  simp [aux, grow, fromBlocks_multiply]
end

variable (k ι) in
@[implicit_reducible]
def up : LB k ⥤ LB k where
  obj A := ⟨A.X, A.idx ⊕ ι⟩
  map f := ⟨f.base, grow ι f.mat, grow_inj ι f.inj⟩
  map_id _ := Hom.ext rfl (grow_one ι)
  map_comp f g := Hom.ext rfl <| (grow_mul ..).trans (by rw [← map_grow]; rfl)

@[simp] lemma up_obj_X : ((up k ι).obj A).X = A.X := rfl
@[simp] lemma up_obj_idx : ((up k ι).obj A).idx = (A.idx ⊕ ι) := rfl
@[simp] lemma up_map_base (f : A ⟶ B) : ((up k ι).map f).base = f.base := rfl
@[simp] lemma up_map_mat (f : A ⟶ B) : ((up k ι).map f).mat = grow ι f.mat := rfl

variable (k ι) in
def left : 𝟭 _ ⟶ up k ι where
  app _ := simple (𝟙 _) .inl
  naturality _ _ f := Hom.ext (by simp) (by simp [map_embMat, grow_inl])

variable (k ι) in
def right : base k ⋙ plain k ι ⟶ up k ι where
  app _ := simple (𝟙 _) .inr
  naturality A B f := by
    apply Hom.ext
    · exact ((Category.comp_id f.base).trans (Category.id_comp _).symm)
    have eqn : (embMat _ (Function.Embedding.inr : ι ↪ B.idx ⊕ ι)).map (funMap f.base)
        * (1 : Matrix ι ι (funcs A.X)) = grow ι f.mat * embMat _ .inr := by
      rw [map_embMat, Matrix.mul_one, grow_inr]
    exact eqn

variable (k) in
def bigger (e : ι ↪ κ) : up k ι ⟶ up k κ where
  app _ := simple (𝟙 _) (.sumMap (.refl _) e)
  naturality _ _ f := Hom.ext (by simp) (by simp [map_embMat, grow_sumMap])

variable (k) in
lemma left_bigger (e : ι ↪ κ) : left k ι ≫ bigger k e = left k κ := by
  apply NatTrans.ext; funext A
  simp only [left, bigger, NatTrans.comp_app]
  rw [simple_comp]
  rfl

variable (k) in
lemma right_bigger (e : ι ↪ κ) :
    right k ι ≫ bigger k e = Functor.whiskerLeft _ (plainEmb k e) ≫ right k κ := by
  apply NatTrans.ext; funext A
  simp only [right, bigger, plainEmb, NatTrans.comp_app, Functor.whiskerLeft_app]
  erw [simple_comp, simple_comp]
  rfl

/-! ### Projectivization -/

abbrev projObj (A : LB k) : SchFT k :=
  (rel A.idx A.X.X).post A.X.π

def projMap (f : A ⟶ B) : projObj A ⟶ projObj B :=
  ⟨(relMat f.mat f.inj).hom ≫ (relCart B.idx f.base.hom).hom, by simp [projObj]⟩

lemma projMap_id : projMap (𝟙 A) = 𝟙 _ := by
  apply SFT.Hom.ext
  simp [projMap, relMat_one]

lemma projMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    projMap (f ≫ g) = projMap f ≫ projMap g := by
  apply SFT.Hom.ext
  simp only [projMap, SFT.comp_hom, comp_base]
  rw [relCart_comp]
  have hm : relMat (f ≫ g).mat (f ≫ g).inj = relMat f.mat f.inj ≫
      relMat (g.mat.map (funMap f.base)) (g.inj.map _) := relMat_mul ..
  rw [hm, SFT.comp_hom, SFT.Cart.comp_hom, Category.assoc, Category.assoc]
  rw [(relCart_comm_relMat _ _ _).eq_assoc]

variable (k) in
@[implicit_reducible]
def proj : LB k ⥤ SchFT k where
  obj := projObj
  map := projMap
  map_id _ := projMap_id
  map_comp := projMap_comp

lemma proj_map_hom (f : A ⟶ B) :
    ((proj k).map f).hom = (relMat f.mat f.inj).hom ≫ (relCart B.idx f.base.hom).hom := rfl

lemma proj_map_base (f : A ⟶ B) :
    ((proj k).map f).hom ≫ (rel B.idx B.X.X).π =
      (rel A.idx A.X.X).π ≫ f.base.hom := by
  simp [proj_map_hom]

lemma proj_map_simple (f : A.X ⟶ B.X) (e : A.idx ↪ B.idx) :
    ((proj k).map (simple f e)).hom =
      (relEmb _ e).hom ≫ (relCart B.idx f.hom).hom := by
  rw [relEmb_eq]
  rfl

abbrev projSp (k : Type) [Field k] (ι : Type) [Finite ι] := rel ι (Sp k)

/-- Trivialization. -/
def frame (A : LB k) : (proj k).obj A ≅ A.X.prod (projSp k A.idx) :=
  SFT.isoMk (relCart A.idx A.X.π).pb.flip.isoPullback
    ((relCart A.idx A.X.π).pb.flip.isoPullback_hom_fst_assoc _)

@[reassoc] lemma frame_fst (A : LB k) :
    (frame A).hom.hom ≫ (SFT.fst ..).hom = (rel A.idx A.X.X).π :=
  IsPullback.isoPullback_hom_fst _

@[reassoc] lemma frame_snd (A : LB k) :
    (frame A).hom.hom ≫ (SFT.snd ..).hom = (relCart A.idx A.X.π).hom :=
  IsPullback.isoPullback_hom_snd _

@[reassoc] lemma frame_simple (f : A.X ⟶ B.X) (e : A.idx ↪ B.idx) :
    (proj k).map (simple f e) ≫ (frame B).hom =
      (frame A).hom ≫ SFT.prodMap f (relEmb (Sp k) e) := by
  apply SFT.prod_ext
  · rw [Category.assoc, Category.assoc, SFT.prodMap_fst]
    apply SFT.Hom.ext
    rw [SFT.comp_hom, SFT.comp_hom, SFT.comp_hom, SFT.comp_hom, frame_fst,
      frame_fst_assoc, proj_map_base, simple_base]
  · rw [Category.assoc, Category.assoc, SFT.prodMap_snd]
    apply SFT.Hom.ext
    rw [SFT.comp_hom, SFT.comp_hom, SFT.comp_hom, SFT.comp_hom, frame_snd,
      frame_snd_assoc, proj_map_simple, Category.assoc, ← SFT.Cart.comp_hom,
      ← relCart_comp, f.over]
    exact relCart_comm_relEmb ..

lemma frame_simple_of_mat {f : A ⟶ B} {e : A.idx ↪ B.idx}
    (h : f.mat = embMat _ e) :
    (proj k).map f ≫ (frame B).hom =
      (frame A).hom ≫ SFT.prodMap f.base (relEmb (Sp k) e) := by
  have w : f = simple f.base e := Hom.ext rfl h
  rw [w]
  exact frame_simple ..

lemma frame_one {W V : SchFT k}
    {f : (plain k ι).obj W ⟶ (plain k ι).obj V} (h : f.mat = (1 : Matrix ι ι (funcs W))) :
    (proj k).map f ≫ (frame _).hom =
      (frame _).hom ≫ SFT.prodMap f.base (𝟙 (projSp k ι)) := by
  rw [← relEmb_refl (ι := ι)]
  apply frame_simple_of_mat
  exact h.trans (embMat_refl (ι := ι)).symm

end LB

open LB Cell

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev BundleCell (k : Type) [Field k] := Cell (LB k)
variable {A B : BundleCell k} {X Y : Cell (SchFT k)}

abbrev ground (A : BundleCell k) := A.map (base k)
abbrev project (A : BundleCell k) := A.map (proj k)
abbrev high (ι : Type) [Fintype ι] [DecidableEq ι] (A : BundleCell k) := A.map (up k ι)
abbrev trivialize (ι : Type) [Fintype ι] [DecidableEq ι] (X : Cell (SchFT k)) := X.map (plain k ι)

abbrev groundMap (f : A ⟶ B) := mapMap (base k) f
abbrev projectMap (f : A ⟶ B) := mapMap (proj k) f
variable (ι) in abbrev highMap (f : A ⟶ B) := mapMap (up k ι) f
variable (ι) in abbrev trivializeMap (f : X ⟶ Y) := mapMap (plain k ι) f

/-! ### Entry calculations for Cells -/

section
variable {D E : Type*} [Category* D] [Category* E]
variable {M N R : Cell D}

def Entry (f : M ⟶ N) (i j) (a : M.X i ⟶ N.X j) : Prop :=
  f.Row i j (FreeAbelianGroup.of a)

namespace Entry

variable {i : M.ι} {j : N.ι} {a : M.X i ⟶ N.X j} {f : M ⟶ N}

lemma cong (h : Entry f i j a) {b} (e : a = b) : Entry f i j b := e ▸ h

lemma same (h : Entry f i j a) {g b} (h' : Entry g i j b) (l : N.ι) (e : a = b) :
    f.f i l = g.f i l :=
  Hom.Row.unique (h.cong e) h' l

lemma id (i : M.ι) : Entry (𝟙 M) i i (𝟙 _) := Hom.Row.id i

lemma comp (h : Entry f i j a) {g : N ⟶ R} {l b} (h' : Entry g j l b) :
    Entry (f ≫ g) i l (a ≫ b) := by
  unfold Entry; rw [← ZArrow.of_comp_of]
  exact Hom.Row.comp h h'

lemma map (h : Entry f i j a) (F : D ⥤ E) :
    Entry (mapMap F f) i j (F.map a) := by
  unfold Entry; rw [← ZArrow.mapZ_of]
  exact Hom.Row.map F h

lemma singleMap {U V : D} (m : U ⟶ V) : Entry (singleMap m) () () m :=
  ⟨rfl, fun ⟨⟩ h => (h rfl).elim⟩

lemma tensor [MonoidalCategory D] {M' N' : Cell D} (h : Entry f i j a) {g : M' ⟶ N'}
    {i' j' b} (h' : Entry g i' j' b) :
    Entry (f ⊗ₘ g) (i,i') (j,j') (a ⊗ₘ b) := by
  rw [tensorHom_eq]; unfold Entry
  simpa using! Hom.Row.tensorMap (MonoidalCategory.tensor D) h h'

lemma trans (M : Cell D) {F G : D ⥤ E} (t : F ⟶ G) (i) :
    Entry (M.mapTrans t) i i (t.app (M.X i)) :=
  (mapTrans_spot M t i).toRow

variable {E' : Type*} [Category* E']

lemma compIso (M : Cell D) (F : D ⥤ E) (G : E ⥤ E') (i) :
    Entry (M.mapCompIso F G).hom i i (𝟙 (G.obj (F.obj (M.X i)))) :=
  (mapCompIso_hom_spot M F G i).toRow

lemma compIsoInv (M : Cell D) (F : D ⥤ E) (G : E ⥤ E') (i) :
    Entry (M.mapCompIso F G).inv i i (𝟙 (G.obj (F.obj (M.X i)))) :=
  (mapCompIso_inv_spot M F G i).toRow

lemma idIso (M : Cell D) (i) : Entry M.mapIdIso.hom i i (𝟙 (M.X i)) :=
  (mapIdIso_hom_spot ..).toRow

lemma idIsoInv (M : Cell D) (i) : Entry M.mapIdIso.inv i i (𝟙 (M.X i)) :=
  (mapIdIso_inv_spot ..).toRow

end Entry
end

/-! ### The arrows A → A ⊕ triv ← triv -/

variable (ι) in
def enterHigh (A : BundleCell k) : A ⟶ high ι A :=
  A.mapIdIso.inv ≫ A.mapTrans (LB.left k ι)

variable (ι) in
def side (A : BundleCell k) : trivialize ι (ground A) ⟶ high ι A :=
  (A.mapCompIso _ _).inv ≫ A.mapTrans (LB.right k ι)

variable (ι) in
lemma enterHigh_nat (f : A ⟶ B) :
    f ≫ enterHigh ι B = enterHigh ι A ≫ highMap ι f := by
  unfold enterHigh highMap
  rw [Category.assoc, Iso.eq_inv_comp, ← Category.assoc, ← mapIdIso_naturality]
  rw [Category.assoc, Iso.hom_inv_id_assoc, mapTrans_naturality]

variable (ι) in
lemma side_nat (f : A ⟶ B) :
    trivializeMap ι (groundMap f) ≫ side ι B = side ι A ≫ highMap ι f := by
  unfold side highMap trivializeMap groundMap
  rw [Category.assoc, Iso.eq_inv_comp, ← Category.assoc, ← mapCompIso_naturality]
  rw [Category.assoc, Iso.hom_inv_id_assoc, mapTrans_naturality]

variable (ι) in
lemma enterHigh_entry (A : BundleCell k) (i) :
    Entry (enterHigh ι A) i i ((LB.left k ι).app (A.X i)) :=
  ((Entry.idIsoInv A i).comp (Entry.trans A (left k ι) i)).cong (Category.id_comp _)

variable (ι) in
lemma side_entry (A : BundleCell k) (i) :
    Entry (side ι A) i i ((LB.right k ι).app (A.X i)) :=
  ((Entry.compIsoInv A (base k) (plain k ι) i).comp
    (Entry.trans A (right k ι) i)).cong (Category.id_comp _)

def wider (A : BundleCell k) (e : ι ↪ κ) : high ι A ⟶ high κ A :=
  A.mapTrans (bigger k e)

def plainWider (X : Cell (SchFT k)) (e : ι ↪ κ) : trivialize ι X ⟶ trivialize κ X :=
  X.mapTrans (plainEmb k e)

lemma enterHigh_wider (A : BundleCell k) (e : ι ↪ κ) :
    enterHigh ι A ≫ wider A e = enterHigh κ A := by
  unfold enterHigh wider
  rw [Category.assoc, ← mapTrans_comp, left_bigger]

lemma side_wider (A : BundleCell k) (e : ι ↪ κ) :
    side ι A ≫ wider A e = plainWider (ground A) e ≫ side κ A := by
  ext i j
  exact ((side_entry ι A i).comp (Entry.trans A (bigger k e) i)).same
    ((Entry.trans (ground A) (plainEmb k e) i).comp (side_entry κ A i)) j
    (NatTrans.congr_app (right_bigger k e) _)

variable (ι) in
def groundPlain (X : Cell (SchFT k)) : ground (trivialize ι X) ≅ X :=
  (X.mapCompIso _ _).symm ≪≫ X.mapIdIso

variable (ι) in
lemma groundPlain_entry (X : Cell (SchFT k)) (i) :
    Entry (groundPlain ι X).hom i i (𝟙 (X.X i)) :=
  ((Entry.compIsoInv X (plain k ι) (base k) i).comp (Entry.idIso X i)).cong
    (Category.comp_id _)

variable (ι) in
lemma ground_enterHigh (A : BundleCell k) :
    groundMap (enterHigh ι A) = (A.mapCompIso (up k ι) (base k)).hom := by
  ext i j
  exact ((enterHigh_entry ι A i).map (base k)).same
    (Entry.compIso A (up k ι) (base k) i) j rfl

variable (ι) in
lemma isIso_ground_enterHigh (A : BundleCell k) :
    IsIso (groundMap (enterHigh ι A)) :=
  (ground_enterHigh ι A).symm ▸ (A.mapCompIso (up k ι) (base k)).isIso_hom

variable (ι) in
lemma ground_side (A : BundleCell k) :
    groundMap (side ι A) =
      (groundPlain ι (ground A)).hom ≫ groundMap (enterHigh ι A) := by
  ext i j
  exact ((side_entry ι A i).map (base k)).same
    ((groundPlain_entry ι (ground A) i).comp ((enterHigh_entry ι A i).map (base k))) j rfl

variable (ι) in
lemma isIso_ground_side (A : BundleCell k) :
    IsIso (groundMap (side ι A)) := by
  have := isIso_ground_enterHigh ι A
  rw [ground_side]; infer_instance

/-! ### Trivialization calculations -/

abbrev PS (k : Type) [Field k] (ι : Type) [Finite ι] : Cell (SchFT k) :=
  Cell.single (projSp k ι)

abbrev PSMap (k : Type) [Field k] {ι κ : Type} [Finite ι] [Finite κ]
    (e : ι ↪ κ) : PS k ι ⟶ PS k κ :=
  singleMap (relEmb (Sp k) e)

variable (k ι) in
def frameNat :
    plain k ι ⋙ proj k ≅
      Prod.sectL _ (projSp k ι) ⋙ MonoidalCategory.tensor _ :=
  NatIso.ofComponents (fun W => frame ((plain k ι).obj W))
    (fun f => frame_one (f := (plain k ι).map f) rfl)

variable (ι) in
def plainFrame (X : Cell (SchFT k)) : project (trivialize ι X) ≅ X ⊗ PS k ι :=
  (X.mapCompIso _ _).symm ≪≫ X.mapNatIso (frameNat k ι) ≪≫
    (tensorSingleRight _ X (projSp k ι)).symm

variable (ι) in
lemma plainFrame_entry (X : Cell (SchFT k)) (i) :
    Entry (plainFrame ι X).hom i (i, ()) (frame ((trivialize ι X).X i)).hom := by
  have h : Entry (tensorSingleRight (MonoidalCategory.tensor _) X (projSp k ι)).inv i
      (i, ()) (𝟙 (X.X i ⊗ projSp k ι)) :=
    (tensorSingleRight_inv_spot _ X (projSp k ι) i).toRow
  refine ((Entry.compIsoInv X (plain k ι) (proj k) i).comp
    ((Entry.trans X (frameNat k ι).hom i).comp h)).cong ?_
  erw [Category.id_comp, Category.comp_id]
  rfl

variable (ι) in
lemma plainFrame_nat (f : X ⟶ Y) :
    projectMap (trivializeMap ι f) ≫ (plainFrame ι Y).hom =
      (plainFrame ι X).hom ≫ (f ⊗ₘ 𝟙 _) := by
  unfold projectMap trivializeMap plainFrame
  rw [Cell.tensorHom_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, mapNatIso_hom, Category.assoc]
  rw [Iso.eq_inv_comp, ← Category.assoc, ← mapCompIso_naturality, Category.assoc,
    Iso.hom_inv_id_assoc, mapTrans_naturality_assoc]
  congr 1
  erw [Iso.eq_inv_comp, ← Category.assoc, ← tensorSingleRight_naturality]
  simp

lemma plainFrame_wider (X : Cell (SchFT k)) (e : ι ↪ κ) :
    projectMap (plainWider X e) ≫ (plainFrame κ X).hom =
      (plainFrame ι X).hom ≫ (𝟙 _ ⊗ₘ PSMap k e) := by
  ext i j
  exact (((Entry.trans X (plainEmb k e) i).map (proj k)).comp
    (plainFrame_entry κ X i)).same
    ((plainFrame_entry ι X i).comp
      ((Entry.id (M := X) i).tensor (Entry.singleMap (relEmb (Sp k) e)))) j
    (frame_simple (A := (trivialize ι X).X i) (B := (trivialize κ X).X i) (𝟙 _) e)

variable (k ι κ) in
def plainUp : plain k ι ⋙ up k κ ≅ plain k (ι ⊕ κ) :=
  NatIso.ofComponents (fun W => Iso.refl ((plain k (ι ⊕ κ)).obj W))
    (fun f => by
      erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact LB.Hom.ext rfl (grow_one κ))

variable (ι κ) in
def plainHigh (X : Cell (SchFT k)) :
    high κ (trivialize ι X) ≅ trivialize (ι ⊕ κ) X :=
  (X.mapCompIso _ _).symm ≪≫ X.mapNatIso (plainUp k ι κ)

variable (ι κ) in
lemma plainHigh_entry (X : Cell (SchFT k)) (i) :
    Entry (plainHigh ι κ X).hom i i (𝟙 ((trivialize (ι ⊕ κ) X).X i)) :=
  ((Entry.compIsoInv X (plain k ι) (up k κ) i).comp
    (Entry.trans X (plainUp k ι κ).hom i)).cong (Category.id_comp _)

variable (ι κ) in
lemma enterHigh_plainHigh (X : Cell (SchFT k)) :
    enterHigh κ (trivialize ι X) ≫ (plainHigh ι κ X).hom = plainWider X .inl := by
  ext i j
  exact ((enterHigh_entry κ (trivialize ι X) i).comp (plainHigh_entry ι κ X i)).same
    (Entry.trans X (plainEmb k .inl) i) j (Category.comp_id _)

variable (ι κ) in
lemma side_plainHigh (X : Cell (SchFT k)) :
    side κ (trivialize ι X) ≫ (plainHigh ι κ X).hom =
      trivializeMap κ (groundPlain ι X).hom ≫ plainWider X .inr := by
  ext i j
  refine ((side_entry κ (trivialize ι X) i).comp (plainHigh_entry ι κ X i)).same
    (((groundPlain_entry ι X i).map (plain k κ)).comp
      (Entry.trans X (plainEmb k .inr) i)) j ?_
  erw [Category.comp_id, (plain k κ).map_id, Category.id_comp]
  rfl

def RankOn (A : BundleCell k) (p : ℕ → Prop) : Prop :=
  ∀ i, p (Fintype.card (A.X i).idx)

abbrev Rank (A : BundleCell k) (n : ℕ) : Prop := RankOn A (· = n)

variable {r : ℕ}

lemma Rank.cone (f : A ⟶ B) (ha : Rank A r) (hb : Rank B r) : Rank (cone f) r := by
  rintro (i|i)
  · exact ha i
  · exact hb i

variable (ι) in
lemma rank_trivialize (X : Cell (SchFT k)) : Rank (trivialize ι X) (Fintype.card ι) :=
  fun _ => rfl

variable (ι) in
lemma Rank.high (ha : Rank A r) : Rank (high ι A) (r + Fintype.card ι) := by
  intro i
  exact Fintype.card_sum.trans (congrArg (· + _) (ha i))

/-- Rank-independent, cohomological five-term devissage. -/
lemma rank_induction (p : ℕ → Prop) (P : BundleCell k → Prop)
    (triv : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], p (Fintype.card ι) →
      ∀ X, P (trivialize ι X))
    (exists_rank : ∃ n, p n)
    (iso : ∀ {A B : BundleCell k}, (A ≅ B) → P A → P B)
    (step : ∀ {A B : BundleCell k} (f : A ⟶ B),
      P A → P B → P (A.shift 1) → P (B.shift 1) → P (cone f))
    (A : BundleCell k) (hp : RankOn A p) : P A := by
  induction hn : Fintype.card A.ι using Nat.strong_induction_on generalizing A with
  | h n ih =>
  cases isEmpty_or_nonempty A.ι
  · obtain ⟨m,hm⟩ := exists_rank
    let B := trivialize (Fin m) (Cell.empty (SchFT k))
    have : IsEmpty B.ι := ⟨by rintro ⟨⟩⟩
    exact iso ((isoEmpty B).symm ≪≫ isoEmpty A)
      (triv (Fin m) (by simpa) (Cell.empty (SchFT k)))
  · obtain ⟨i,hi⟩ := A.topDegree_exists
    have atom (d : ℤ) : P ((Cell.single (A.X i)).shift d) := by
      refine iso (mapShiftIso (Cell.single (A.X i).X) (plain k (A.X i).idx) d ≪≫
        shiftIso (mapSingleIso _ _) d) ?_
      exact triv _ (hp i) _
    let m := Fintype.card (A.peel i hi).low.ι
    have lt : m < n := Nat.lt_of_succ_le ((A.card_peel i hi).trans hn).le
    apply iso (A.peelIso i hi)
    apply step
    · exact atom _
    · exact ih m lt _ (fun j => hp j.val) rfl
    · exact iso (shiftAddIso ..) (atom _)
    · exact ih m lt _ (fun j => hp j.val) rfl

/-! ### Five lemma in the fixed-degree exact-sequence format -/

open Function

structure ConeCoh (D : Type*) [Category* D] where
  obj : Cell D → Type
  [add : ∀ X, AddCommGroup (obj X)]
  [mod : ∀ X, Module ℂ (obj X)]
  pull : ∀ {X Y}, (Y ⟶ X) → obj X →ₗ[ℂ] obj Y
  iso : ∀ {X Y} (e : X ≅ Y), Bijective (pull e.hom)
  left : ∀ {X Y} (f : X ⟶ Y), Exact (pull (shiftMap f 1)) (pull (πCone f))
  center : ∀ {X Y} (f : X ⟶ Y), Exact (pull (πCone f)) (pull (inCone f))
  right : ∀ {X Y} (f : X ⟶ Y), Exact (pull (inCone f)) (pull f)

namespace ConeCoh

attribute [instance] add mod

variable {D : Type*} [Category* D] {I : Type}

@[implicit_reducible]
def via (s : k →+* ℂ) (d : DGF D (SchFT k)) (i : ℤ) : ConeCoh D where
  obj X := DH s d X i
  pull := DRes s d i
  iso e := (isoH s i (d.functor.mapIso e)).bijective
  left f := exact_left s d f i
  center f := exact_center s d f i
  right f := exact_right s d f i

lemma exact_pi {M N P : I → Type} [∀ i, Zero (P i)]
    {f : ∀ i, M i → N i} {g : ∀ i, N i → P i}
    (h : ∀ i, Exact (f i) (g i)) : Exact (Pi.map f) (Pi.map g) := by
  intro y
  constructor
  · intro e
    choose x hx using fun i => (h i (y i)).mp (congrFun e i)
    exact ⟨x,funext hx⟩
  · rintro ⟨x,rfl⟩
    exact funext fun i => (h i _).mpr ⟨x i,rfl⟩

@[implicit_reducible]
def pi (F : I → ConeCoh D) : ConeCoh D where
  obj X := ∀ i, (F i).obj X
  pull f := LinearMap.piMap (fun i => (F i).pull f)
  iso e := Bijective.piMap (fun i => (F i).iso e)
  left f := exact_pi (fun i => (F i).left f)
  center f := exact_pi (fun i => (F i).center f)
  right f := exact_pi (fun i => (F i).right f)

variable (F G : ConeCoh D) (t : ∀ X, F.obj X →ₗ[ℂ] G.obj X)
variable (nat : ∀ {X Y : Cell D} (f : X ⟶ Y) (x),
  G.pull f (t Y x) = t X (F.pull f x))
include nat

lemma transport {X Y : Cell D} (e : X ≅ Y) (b : Bijective (t X)) : Bijective (t Y) := by
  apply ((G.iso e).of_comp_iff' _).mp
  have eqn : G.pull e.hom ∘ t Y = t X ∘ F.pull e.hom := funext (nat _)
  rw [eqn]
  exact b.comp (F.iso e)

lemma step {X Y : Cell D} (f : X ⟶ Y)
    (a : Bijective (t X)) (b : Bijective (t Y))
    (c : Bijective (t (X.shift 1))) (d : Bijective (t (Y.shift 1))) :
    Bijective (t (cone f)) :=
  LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (LinearMap.ext (nat (shiftMap f 1))) (LinearMap.ext (nat (πCone f)))
    (LinearMap.ext (nat (inCone f))) (LinearMap.ext (nat f))
    (F.left f) (F.center f) (F.right f) (G.left f) (G.center f) (G.right f)
    d.2 c b a.1

end ConeCoh
end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
