module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreH
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreRules
public import OAI.NumberTheory.Transcendence.Geo.Betti.MV
public import OAI.NumberTheory.Transcendence.Curves.Cobar.Tensor
import OAI.NumberTheory.Transcendence.Geo.An.AffSpace
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.MixedTate.MT.Pointed
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.PD.Line
import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Local

/-!
# Relative cellular criterion for Gauge agreement

For a cell over a pointed scheme Y:
* Rendering into the over-category for the purpose of forming the cobar construction.
* Total scheme (forget Y); also after restriction to the given point,
  and relative (total modulo fibre). All DG functorial.
* Geometry of the Tate twist, including projection formula.
* Betti facts, in particular validity of testing concentration on total schemes.
* `Good.grade`: concentration consequences of the cutting rules,
  including concentration for the cobar tower via contraction on the base case.
* Vertical-relative cohomology of a good object injects into colimit cobar
  cohomology, itself detected on loop and fibre cohomology. See
  `agreeCone` and `agreeRel` (arguing always at finite levels).
* `Controlled.agree`: resulting comparison theorem — two gauge involutions
  fixing Tate and agreeing on loop objects agree on total cohomology of all
  controlled cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry MonoidalCategory Cell Curves

variable {k : Type} [Field k] (s : k →+* ℂ)
variable (Y : SchFT k)

/-- Realize as object of the over-category. -/
@[implicit_reducible]
def over : SFT Y.X ⥤ Over Y where
  obj X := Over.mk (show X.post Y.π ⟶ Y from ⟨X.π,rfl⟩)
  map f := Over.homMk (f.post Y.π) (SFT.Hom.ext f.over)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

abbrev render := mapDG (over Y)

/-- Total scheme. Chosen to literally factor through the over-category. -/
abbrev total := (render Y).comp (mapDG (Over.forget Y))

def totalIso (A : Cell (SFT Y.X)) :
    (total Y).obj A ≅ A.map (SFT.postFunctor Y.π) :=
  (mapCompIso A (over Y) (Over.forget Y)).symm

variable {Y}

def point (y : 𝟙_ _ ⟶ Y) : SFT Y.X :=
  ⟨_,y.hom⟩

abbrev timesDG (K : Cell (SFT Y.X)) :=
  tensorRightDG (MonoidalCategory.tensor _) K

abbrev fibreDG (y : 𝟙_ _ ⟶ Y) :=
  (timesDG (single (point y))).comp (total Y)

abbrev relDG (y : 𝟙_ _ ⟶ Y) :=
  (timesDG (pair (point y).toBase)).comp (total Y)

def pairIdent {D : Type*} [Category* D] {A B C E : D}
    {f : A ⟶ B} {g : C ⟶ E} (a : A ≅ C) (b : B ≅ E)
    (w : a.hom ≫ g = f ≫ b.hom) : pair f ≅ pair g :=
  coneIso _ _ (singleIso a) (singleIso b) (by
    change singleMap _ ≫ _ = _ ≫ singleMap _
    rw [← singleMap_comp, ← singleMap_comp, w])

def postBase (Y : SchFT k) :
    (𝟙_ (SFT Y.X)).post Y.π ≅ Y :=
  SFT.isoMk (Iso.refl _) rfl

def renderBase (Y : SchFT k) : (render Y).obj (𝟙_ _) ≅ Cobar.total Y :=
  mapSingleIso _ _ ≪≫ singleIso (Over.isoMk (postBase Y) (Category.comp_id _))

section
variable (y : 𝟙_ _ ⟶ Y)

def postPoint :
    (point y).post Y.π ≅ 𝟙_ _ :=
  SFT.isoMk (Iso.refl _) ((Category.id_comp _).trans y.over.symm)

def fibreBase : (fibreDG y).obj (𝟙_ _) ≅ 𝟙_ _ :=
  (total Y).functor.mapIso (λ_ _) ≪≫ totalIso Y _ ≪≫ mapSingleIso _ _ ≪≫ singleIso (postPoint y)

def relBase : (relDG y).obj (𝟙_ _) ≅ pair y :=
  (total Y).functor.mapIso (λ_ _) ≪≫ totalIso Y _ ≪≫ mapPairIso _ _ ≪≫
    pairIdent (postPoint y) (postBase Y)
      (SFT.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm))

variable (A : Cell (SFT Y.X))

def fromFibre : A ⊗ single (point y) ⟶ A :=
  (tensorLeftDG (MonoidalCategory.tensor _) A).mapHom (singleMap (point y).toBase) ≫ (ρ_ A).hom

def fibreCone : A ⊗ pair (point y).toBase ≅ cone (fromFibre y A) :=
  (tensorLeftDG _ A).coneIso _ ≪≫ coneIso _ _ (Iso.refl _) (ρ_ A) (Category.id_comp _)

def totalCone : (relDG y).obj A ≅ cone ((total Y).mapHom (fromFibre y A)) :=
  (total Y).functor.mapIso (fibreCone y A) ≪≫ (total Y).coneIso _

lemma row : Row s (fibreDG y) (total Y) (relDG y) A :=
  row_of_cone _ _ _ _ _ (totalCone y A).symm

end

/-! ## The fibre part rendered over Y is supported at the point -/

abbrev prodRight (Y : SchFT k) (W : SFT Y.X) :=
  Prod.sectL (SFT Y.X) W ⋙ SFT.prodFunctor _

def totalTimes (Y : SchFT k) (A : Cell (SFT Y.X)) (W : SFT Y.X) :
    (total Y).obj (A ⊗ single W) ≅ A.map (prodRight Y W ⋙ SFT.postFunctor Y.π) :=
  totalIso Y _ ≪≫ mapIso _ (tensorSingleRight _ A W) ≪≫ (mapCompIso A _ _).symm

section
variable (y : 𝟙_ _ ⟶ Y)

def pointRender :
    prodRight Y (point y) ⋙ over Y ≅
    (prodRight Y (point y) ⋙ SFT.postFunctor Y.π) ⋙ Cobar.atPt y :=
  NatIso.ofComponents (fun X => Over.isoMk (Iso.refl _) (by
    let W := X.prod (point y)
    have e : CartesianMonoidalCategory.toUnit (W.post Y.π) =
        (SFT.snd X _).post Y.π ≫ (postPoint y).hom := by subsingleton
    change 𝟙 _ ≫ CartesianMonoidalCategory.toUnit (W.post Y.π) ≫ y = _
    refine (Category.id_comp _).trans ?_
    rw [e]
    exact SFT.Hom.ext ((congrArg (· ≫ y.hom) (Category.comp_id _)).trans (SFT.snd X _).over)))
    (by
      intro X Z f
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

def renderFibre (A : Cell (SFT Y.X)) :
    (render Y).obj (A ⊗ single (point y)) ≅ ((fibreDG y).obj A).map (Cobar.atPt y) :=
  mapIso _ (tensorSingleRight _ _ _) ≪≫
    (mapCompIso A (prodRight Y _) (over Y)).symm ≪≫
    mapNatIso A (pointRender y) ≪≫
    mapCompIso _ _ _ ≪≫
    mapIso _ (totalTimes Y _ _).symm

end

/-! ## Testing for equivalences -/

section


private lemma test_affine {X Z V : SchFT k} (a : X ⟶ Z) (b : X.X ⟶ V.X)
    (pb : IsPullback a.hom b Z.π V.π)
    [ContractibleSpace (V.pt (Sp.pt s))] :
    (Betti.pull ℂ (a.an (Sp.pt s))).Qiso :=
  Betti.pull_qiso_equiv (
    ((pb.anProdHomeomorph a.over).toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl _).prodCongr
        (ContractibleSpace.hequiv_unit (V.pt (Sp.pt s))).some)).trans
      (Homeomorph.prodUnique _ _).toHomotopyEquiv)

variable [BettiExcision] (Y) (W : SFT Y.X)

private abbrev push := prodRight Y W ⋙ SFT.postFunctor Y.π

private lemma test_push :
    Test ((push Y W).op ⋙ Betti.via (SFT.anFunctor (Sp.pt s)) ℂ) := by
  let g := push Y W
  let p (A : SFT Y.X) : (g.obj A).X ⟶ A.X := (SFT.fst A W).hom
  have pb {A B : SFT Y.X} (f : A ⟶ B) :
      IsPullback (g.map f).hom (p A) (p B) f.hom :=
    SFT.isPullback_prodMap_id ..
  have mv := Betti.mv_an (Sp.pt s) ℂ
  refine { empty := ?_, square := ?_, aff := ?_ }
  · intro A h
    exact mv.empty ⟨fun x => h.false (p A x)⟩
  · intro _ _ _ _ i f a b h e
    apply mv.square (a := g.map a) (b := g.map b) (h.baseChange (pb i).flip (pb f).flip)
    refine IsPullback.of_bot ?_ ?_ (pb f)
    · rw [(pb b).w, (pb i).w]
      exact (pb a).paste_vert e
    · have w : g.map a ≫ g.map i = g.map b ≫ g.map f := by
        rw [← g.map_comp, ← g.map_comp, (SFT.isPullback_of_hom e).w]
      exact congrArg SFT.Hom.hom w
  · intro ι _
    let c := SFT.Cart.affSpace ι Y.π
    let A := SFT.affSpace ι Y.X
    have := SFT.contractibleSpace_affSpace ι (Sp.pt s)
    refine test_affine s (V := SFT.affSpace ι _) (g.map A.toBase) (p A ≫ c.hom) ?_
    have e : p (SFT.base _) ≫ Y.π = (g.obj (SFT.base _)).π := by
      exact congrArg (· ≫ _) ((SFT.fst (SFT.base _) W).over)
    rw [← e]
    exact (pb _).paste_vert c.pb.flip

variable {Y} {A : Cell (SFT Y.X)}

lemma UZero.total_single (h : UZero A) :
    Null s ((total Y).obj (A ⊗ single W)) := by
  let Q := Betti.via (SFT.anFunctor (Sp.pt s)) ℂ
  exact Null.iso (totalTimes Y A W)
    ((Cx.iso_qiso (cohMapIso A (push Y W) Q)).acyclic_iff.mpr (h _ (test_push s Y W)))

lemma UZero.tot (h : UZero A) : Null s ((total Y).obj A) :=
  Null.iso ((total Y).functor.mapIso (ρ_ A).symm) (h.total_single s (𝟙_ _))

variable (y : 𝟙_ _ ⟶ Y)

lemma UZero.fibre (h : UZero A) : Null s ((fibreDG y).obj A) :=
  h.total_single s _

lemma UZero.rel (h : UZero A) : Null s ((relDG y).obj A) :=
  Null.iso (totalCone y A) (fun i =>
    zeroEx (exact_bd_in s _ (sub_add_cancel i 1)) (h.fibre s y _) (h.tot s _))

end

/-! ## Projection formula -/

section
variable (Y)

def projectionMap (A : SchFT k) (B : SFT Y.X) :
    ((A.baseChange Y.π).prod B).post Y.π ⟶ A.prod (B.post Y.π) :=
  SFT.pair
    ((SFT.fst _ _).post Y.π ≫ ⟨(A.cart Y.π).hom, (A.cart Y.π).pb.w⟩)
    ((SFT.snd _ _).post Y.π)

instance (A : SchFT k) (B : SFT Y.X) : IsIso (projectionMap Y A B) := by
  refine @SFT.isIso_of_hom _ _ _ _ ?_
  let pb := (SFT.prod_pb (A.baseChange Y.π) B).paste_horiz (A.cart Y.π).pb
  exact (pb.isoIsPullback _ _ (SFT.prod_pb A (B.post Y.π))).isIso_hom

lemma projectionMap_nat {A A' : SchFT k} {B B' : SFT Y.X}
    (f : A ⟶ A') (g : B ⟶ B') :
    (SFT.prodMap (f.baseChange Y.π) g).post Y.π ≫ projectionMap Y A' B' =
      projectionMap Y A B ≫ SFT.prodMap f (g.post Y.π) := by
  apply SFT.prod_ext <;> simp [projectionMap]
  · rw [← Category.assoc, ← SFT.post_comp, SFT.prodMap_fst, SFT.post_comp, Category.assoc]
    congr 1
    exact SFT.Hom.ext (SFT.comm_baseChange f Y.π)
  · rw [← SFT.post_comp, SFT.prodMap_snd, SFT.post_comp]

abbrev actOver :=
  (SFT.baseChangeFunctor Y.π).prod (𝟭 _) ⋙ SFT.prodFunctor _

def projectionIso (A : SchFT k) (B : SFT Y.X) := asIso (projectionMap Y A B)

def projection :
    actOver Y ⋙ over Y ≅ (𝟭 _).prod (over Y) ⋙ Cobar.relProd Y :=
  NatIso.ofComponents (fun (A,B) => Over.isoMk (projectionIso Y A B) (by
    let V := (A.baseChange Y.π).prod B
    change projectionMap Y A B ≫ SFT.snd _ _ ≫ ((over Y).obj B).hom = ((over Y).obj V).hom
    rw [projectionMap, ← Category.assoc, SFT.pair_snd]
    exact SFT.Hom.ext (SFT.snd _ _).over))
  (by
    rintro ⟨A,B⟩ ⟨A',B'⟩ f
    exact Over.OverMorphism.ext (projectionMap_nat Y _ _))

abbrev constant (A : Cell (SchFT k)) :=
  A.map (SFT.baseChangeFunctor Y.π)

def renderConstant (A : Cell (SchFT k)) (B : Cell (SFT Y.X)) :
    (render Y).obj (constant Y A ⊗ B) ≅ Cobar.act A ((render Y).obj B) :=
  (render Y).functor.mapIso
    (tensorIso (Iso.refl _) (mapIdIso B).symm ≪≫ tensorMapMapIso _ _ _ _ _) ≪≫
  (tensorComparisonIso A B (projection Y).symm).symm ≪≫
  Cell.tensorIso _ (mapIdIso A) (Iso.refl _)

def totalConstant (A : Cell (SchFT k)) (B : Cell (SFT Y.X)) :
    (total Y).obj (constant Y A ⊗ B) ≅ A ⊗ (total Y).obj B :=
  mapIso _ (renderConstant Y A B) ≪≫ Cobar.forgetAct _ _

def strafeConstant (A : Cell (SchFT k)) (B K : Cell (SFT Y.X)) :
    (total Y).obj ((constant Y A ⊗ B) ⊗ K) ≅ A ⊗ (total Y).obj (B ⊗ K) :=
  (total Y).functor.mapIso (α_ _ _ _) ≪≫ totalConstant Y _ _

end

/-! ## The Tate axis -/

variable (k) in
abbrev Tate := pair (Gm.toA1 k)

section


variable (Y)

private def axisA1 (k : Type) [Field k] : Axis (Sp k) ≅ A1 k where
  hom := A1.ofCoord (AffineSpace.coord (Sp k) ())
  inv := SFT.toAffSpace _ (fun _ => A1.coord k)
  hom_inv_id := by
    apply SFT.affSpace_ext
    rintro ⟨⟩
    rw [SFT.affCoord_comp, SFT.affCoord_toAffSpace, SFT.affCoord_id]
    exact A1.ofCoord_coord _
  inv_hom_id := by
    apply A1.sft_ext
    change (SFT.toAffSpace _ _).hom.appTop ((A1.ofCoord _).hom.appTop _) = A1.coord k
    rw [A1.ofCoord_coord]
    exact congrFun (SFT.affCoord_toAffSpace ..) ()

private lemma axisA1_origin (k : Type) [Field k] :
    origin _ ≫ (axisA1 k).hom = A1.sectionOf (0 : k) := by
  apply A1.sft_ext
  change (origin _).hom.appTop ((A1.ofCoord _).hom.appTop _) = _
  rw [A1.ofCoord_coord]
  rw [A1.sectionOf_coord, map_zero]
  exact congrFun (SFT.affCoord_toAffSpace _ 0) ()

private def axisCart : SFT.Cart Y.π (Axis Y.X) (A1 k) :=
  ((SFT.Cart.affSpace Unit Y.π).comp (.ofIso (axisA1 k))).cast (Category.comp_id _)

private lemma axisCart_origin : (SFT.Cart.base Y.π).Comm (axisCart Y)
    (origin _) (A1.sectionOf (0 : k)) := by
  have e : (SFT.Cart.base Y.π).Comm (.affSpace Unit Y.π) (origin _) (origin _) := by
    rw [SFT.Cart.comm_affSpace_iff]
    simp [origin]
  unfold SFT.Cart.Comm axisCart at *
  rw [SFT.Cart.cast_hom]
  change _ ≫ (SFT.Cart.affSpace Unit Y.π).hom ≫ (axisA1 k).hom.hom = _
  rw [← Category.assoc, e, Category.assoc, ← SFT.comp_hom, axisA1_origin]

variable [AlgebraicGeometry.IsReduced Y.X]

open AlgebraicGeometry.SFT.Locus in
lemma constant_tate : Nonempty (constant Y (Tate k) ≅ TateAxis Y.X) := by
  let e := ((A1 k).cart Y.π).iso (axisCart Y)
  let j := (Gm.toA1 k).baseChange Y.π ≫ e.hom
  have w : ((Gm k).cart Y.π).Comm (axisCart Y) j (Gm.toA1 k) := by
    simpa only [Category.comp_id] using
      (SFT.comm_baseChange (Gm.toA1 k) Y.π).comp (((A1 k).cart Y.π).comm_iso (axisCart Y))
  have tp := (SFT.thomPair_toA1 k).toTruePair.of_cart (axisCart_origin Y) w
  have := tp.openImm
  have red : AlgebraicGeometry.IsReduced (Axis Y.X).X := Smooth.isReduced (Axis Y.X).π
  have red' := Smooth.isReduced j.hom
  let E := (⊤ : (Axis Y.X).Locus).identify (𝟙 _) (by simp; rfl)
  let J := (punctured Y.X).identify j tp.range
  refine ⟨mapPairIso _ _ ≪≫ pairIdent J (e ≪≫ E) ?_⟩
  rw [← cancel_mono (⊤ : (Axis Y.X).Locus).imm]
  unfold J E
  erw [Category.assoc, incl_imm, identify_imm, Category.assoc, Iso.trans_hom,
    Category.assoc, identify_imm, Category.comp_id]
  rfl

end

private lemma pure_a1 : Pure s 0 (single (A1 k)) := fun _ hi =>
  (singleB _ _ _ _).toEquiv.subsingleton_congr.mpr (SFT.PlineH.subsingleton_A1 _ _ _ hi)

private lemma gzero :
    Function.Bijective (res s 0 (singleMap (Gm.toA1 k))) := by
  have := pathConnectedSpace_pt_Gm (Sp.pt s)
  have := (A1.anHomeomorph (Sp.pt s)).contractibleSpace
  exact bijective_pullB_singleMap_zero ..

lemma pure_tate : Pure s 2 (Tate k) := by
  intro i hi
  let f := singleMap (Gm.toA1 k)
  have h : Function.Injective (res s i f) := by
    by_cases e : i = 0
    · subst i; exact (gzero s).1
    · exact fun _ _ _ => (pure_a1 s e).elim ..
  have p : Function.Surjective (res s (i-1) f) := by
    by_cases e : i - 1 = 0
    · rw [e]; exact (gzero s).2
    · exact fun _ => ⟨0, (hb_Gm_subsingleton _ _ e (by omega)).elim ..⟩
  have les := coneLES (Betti.via (SFT.anFunctor (Sp.pt s)) ℂ) f
  exact Cx.zero_of_exact_surj_inj (les.right (sub_add_cancel i 1))
    (les.left (sub_add_cancel i 1)) (les.mid i) p h

lemma fixed_tate [HBFinite] {s : k →+* ℂ} {g : Gauge s} (hg : g.chi = 1) :
    Fixed g (Tate k) := by
  refine Fixed.mk fun i x => ?_
  by_cases hi : i = 2
  · subst i
    obtain ⟨y,rfl⟩ := surjEx (exact_bd_in s (singleMap (Gm.toA1 k)) (show (1 : ℤ)+1=2 from rfl))
      (pure_a1 s (by decide)) x
    have h : act g _ _ y = y := by rw [act, g.actB_Gm, hg, one_smul]
    rw [act_bd, h]
  · exact (pure_tate s hi).elim ..

/-! ## Cobar and concentration -/

variable (y : 𝟙_ _ ⟶ Y)

lemma res_homotopic {A B : Cell (SchFT k)} {f g : A ⟶ B}
    (h : Homotopic f g) (n : ℤ) : res s n f = res s n g :=
  LinearMap.ext fun x => DFunLike.congr_fun
    (h.pull_H (Betti.via (SFT.anFunctor (Sp.pt s)) ℂ) n) x

def bar : ProDG (SFT Y.X) k where
  obj u := (render Y).comp (Cobar.functor y u)
  π h _ := Cobar.project y h _
  trans _ _ _ := (Cobar.project_project ..).symm
  nat h := DGF.Natural.whiskerLeft (Cobar.natural_project y h) (render Y)

section
open Function

variable {n : ℤ} [KunB]

lemma pureBlock (hy : Pure s 1 (pair y)) (u : ℕ) :
    Pure s u (Cobar.block y u) := by
  induction u with
  | zero => exact pure_unit _
  | succ u ihu => exact_mod_cast ihu.tensor hy

lemma pureLayer {A : Cell (Over Y)} (hy : Pure s 1 (pair y))
    (ha : Pure s n (Cobar.forget A)) (u : ℕ) : Pure s n (Cobar.layer y u A) := by
  have h := (ha.tensor (pureBlock s y hy u)).shift (-(u:ℤ))
  rwa [add_neg_cancel_right] at h

lemma pureCobar {A : Cell (Over Y)} (hy : Pure s 1 (pair y))
    (ha : Pure s n (Cobar.forget A)) (u : ℕ) : Pure s n (Cobar.obj y u A) := by
  induction u with
  | zero => exact ha.iso (Cobar.baseIso ..)
  | succ u ih =>
    exact Pure.iso (Cobar.lastIso ..)
      (.cone _ (ih.shift (-1)) (pureLayer s y hy ha _))

lemma head_inj {A : Cell (Over Y)} (hy : Pure s 1 (pair y))
    (ha : Pure s n (Cobar.forget A)) (u : ℕ) :
    Injective (res s n (Cobar.head y u A)) := by
  induction u with
  | zero =>
    rw [Cobar.head_zero]
    exact (isoH s n (Cobar.baseIso ..)).injective
  | succ u ih =>
    suffices hp : Injective (res s n (πCone (Cobar.attach y u A))) by
      rw [← Cobar.project_head y _ A (Nat.le_succ u)]
      change Injective (res _ _ (Cobar.proj _ _ _ ≫ _))
      rw [← Cobar.lastIso_proj]
      intro x z e
      simp only [res_comp] at e
      exact ih ((isoH s _ (Columns.Frame.unshift _)).injective (hp
        ((isoH s _ (Cobar.lastIso ..)).injective e)))
    have play := (pureLayer s y hy ha (u+1)).shift 1
    exact injEx (exact_left s (DGF.id _) (Cobar.attach y u A) _) (play (by omega))

lemma pureLoop (hy : Pure s 1 (pair y)) (u : ℕ) : Pure s 0 (Cobar.path y y u) :=
  pureCobar s y hy ((pure_unit _).iso (Cobar.pointIso y)) _

variable {A B : Cell (SFT Y.X)}

omit [KunB] in
lemma bar_base : (bar y).Concentrated s 0 (𝟙_ _) := by
  intro i hi u
  let e := renderBase Y
  let lift := (Cobar.functor y u).functor.mapIso e
  refine ⟨u+1, Nat.le_succ _, fun x => ?_⟩
  obtain ⟨x,rfl⟩ := (isoH s i lift).surjective x
  change res s i (Cobar.project _ (Nat.le_succ _) _) (res s i (Cobar.map _ _ e.hom) x) = 0
  rw [← res_comp, ← Cobar.map_project, res_comp]
  suffices res s i (Cobar.proj y u (Cobar.total Y)) x = 0 by
    rw [show Cobar.project y (Nat.le_succ u) _ = Cobar.proj y u (Cobar.total Y) from rfl,
      this, map_zero]
  rw [res_homotopic _ (Cobar.contract y u), res_comp,
    (pure_unit s hi).elim (res s i (Cobar.sectionTotal y u) x) 0, map_zero]

lemma bar_tensor (T : Cell (SchFT k)) (e : (render Y).obj B ≅ Cobar.act T ((render Y).obj A))
    (h : (bar y).Concentrated s n A) (m : ℤ) (p : Pure s m T) :
    (bar y).Concentrated s (n+m) B := by
  refine h.tensor (fun u => (Cobar.functor y u).functor.mapIso e ≪≫ Cobar.actIso ..) ?_ p
  intro u v l
  change Cobar.project _ l _ ≫ Cobar.map _ _ e.hom ≫ (Cobar.actIso ..).hom =
    (Cobar.map _ _ e.hom ≫ (Cobar.actIso ..).hom) ≫ (𝟙 _ ⊗ₘ Cobar.project _ l _)
  rw [← Cobar.map_project_assoc, Cobar.actIso_project, Category.assoc, id_tensorHom]

end

/-! ## Detecting relative cohomology on loops -/

variable {s} [KunB] [HBFinite]
variable {g h : Gauge s} {n : ℤ} {A B : Cell (SFT Y.X)}

abbrev barHead (u : ℕ) (A : Cell (SFT Y.X)) :
    ((bar y).obj u).obj A ⟶ (total Y).obj A :=
  Cobar.head y u ((render Y).obj A)

lemma agreeCone (hy : Pure s 1 (pair y)) (a : A ⟶ B)
    (hc : Pure s n ((total Y).obj (cone a)))
    (ha : ∀ u, Agree g h (((bar y).obj u).obj A))
    (hb : (bar y).Dies s B n) :
    Agree g h ((total Y).obj (cone a)) := by
  obtain ⟨u,l,k⟩ := hb 0
  intro i x
  by_cases hi : i = n
  case neg => exact (hc hi).elim ..
  subst i
  -- Lift into stage u; it suffices to test there by purity.
  have inj : Function.Injective (res s n (barHead y u (cone a))) :=
    head_inj s y hy hc u
  apply inj
  rw [← act_res, ← act_res]
  -- It dies upon pullback to stage u of B, by the choice of u.
  have w : DRes s ((bar y).obj u) n (inCone a) (res s n (barHead y u (cone a)) x) = 0 := by
    have e : (bar y).π l (cone a) ≫ barHead y 0 (cone a) = barHead y u (cone a) :=
      Cobar.project_head _ _ _ l
    rw [← e, res_comp, ← ProDG.natural, k]
  -- It is thus a boundary; now apply agreement on stage u of A.
  obtain ⟨z,hz⟩ := (exact_center s _ a n _).mp w
  have t := Agree.iso (((bar y).obj u).shiftIso A 1) ((ha u).shift 1)
  rw [← hz, DRes, act_res, act_res, t]

lemma agreeRel (hy : Pure s 1 (pair y)) (loop : ∀ u, Agree g h (Cobar.path y y u))
    (hc : Pure s n ((relDG y).obj A))
    (hf : Agree g h ((fibreDG y).obj A))
    (hd : (bar y).Dies s A n) :
    Agree g h ((relDG y).obj A) := by
  let e : (relDG y).obj A ≅ (total Y).obj (cone (fromFibre y A)) :=
    (total Y).functor.mapIso (fibreCone y A)
  refine Agree.iso e (agreeCone y hy _ (hc.iso e.symm) (fun u => ?_) hd)
  exact Agree.iso ((Cobar.functor y u).functor.mapIso (renderFibre y A) ≪≫
    Cobar.constantIso ..) (hf.tensor (loop u))

/-! ## Consequences for the cutting argument -/

structure GradeTest (g : Gauge s) (n : ℤ) (A : Cell (SFT Y.X)) : Prop where
  pure : Pure s n ((fibreDG y).obj A)
  fixed : Fixed g ((fibreDG y).obj A)
  rel : Pure s (n+1) ((relDG y).obj A)
  cobar : (bar y).Concentrated s n A

variable [BettiExcision] [AlgebraicGeometry.IsReduced Y.X]

lemma Good.grade (hy : Pure s 1 (pair y)) (hg : g*g = 1) (tate : g.chi = 1)
    (a : Good n A) : GradeTest y g n A := by
  induction a with
  | zero n A h =>
    exact ⟨(h.fibre s y).pure, (h.fibre s y).agree, (h.rel s y).pure,
      fun _ hi => .of_zero (fun u => pureCobar s y hy (h.tot s).pure u hi)⟩
  | base =>
    exact ⟨Pure.iso (fibreBase y) (pure_unit _), Agree.iso (fibreBase y) Fixed.unit,
      Pure.iso (relBase y) hy, bar_base _ _⟩
  | shift t _ a =>
    refine ⟨Pure.iso ((fibreDG y).shiftIso _ t) (a.pure.shift t),
      Agree.iso ((fibreDG y).shiftIso _ t) (Agree.shift t a.fixed),
      Pure.iso ((relDG y).shiftIso _ t) ?_, a.cobar.shift t⟩
    rw [add_right_comm]
    exact a.rel.shift t
  | source f _ _ b c =>
    let F := ((fibreDG y).coneIso f).symm
    let R := ((relDG y).coneIso f).symm
    exact ⟨.source _ b.pure (c.pure.iso F), Fixed.source hg _ b.fixed (Agree.iso F c.fixed),
      .source _ b.rel (c.rel.iso R), .source f b.cobar c.cobar⟩
  | target f _ _ a c =>
    let F := ((fibreDG y).coneIso f).symm
    let R := ((relDG y).coneIso f).symm
    exact ⟨.target _ a.pure (c.pure.iso F), Fixed.target hg _ a.fixed (Agree.iso F c.fixed),
      .target _ a.rel (c.rel.iso R), .target f a.cobar c.cobar⟩
  | conical f _ _ a b =>
    let F := (fibreDG y).coneIso f
    let R := (relDG y).coneIso f
    exact ⟨.iso F (.cone _ a.pure b.pure), Agree.iso F (Fixed.cone hg _ a.fixed b.fixed),
      .iso R (.cone _ (by simpa using a.rel) b.rel), .conical f a.cobar b.cobar⟩
  | span B p q h _ ih =>
    change SumId p q at h
    exact ⟨.span (h.map _) (fun i => (ih i).pure),
      Agree.span (h.map _) (fun i => (ih i).fixed), .span (h.map _) (fun i => (ih i).rel),
      .span h (fun i => (ih i).cobar)⟩
  | @twist n A _ a =>
    obtain ⟨e⟩ := constant_tate Y
    let t : A ⊗ TateAxis Y.X ≅ constant Y (Tate k) ⊗ A :=
      β_ _ _ ≪≫ tensorIso e.symm (Iso.refl _)
    let F := (fibreDG y).functor.mapIso t ≪≫ strafeConstant Y (Tate k) A (single (point y))
    let R := (relDG y).functor.mapIso t ≪≫
      strafeConstant Y (Tate k) A (pair (point y).toBase)
    let D := (render Y).functor.mapIso t ≪≫ renderConstant Y (Tate k) A
    refine ⟨.iso F ?_, Agree.iso F (Agree.tensor (fixed_tate tate) a.fixed),
      .iso R ?_, bar_tensor _ _ _ D a.cobar _ (pure_tate _)⟩
    · rw [add_comm]
      exact (pure_tate s).tensor a.pure
    · rw [add_comm n, add_assoc]
      exact (pure_tate s).tensor a.rel

/-- Two involutive gauges that fix Tate and agree on loop objects
also agree on controlled cells. -/
theorem Controlled.agree
    (hy : Pure s 1 (pair y))
    (hg : g*g = 1) (hh : h*h = 1) (tg : g.chi = 1) (th : h.chi = 1)
    (loop : ∀ u, Agree g h (Cobar.path y y u))
    (a : Controlled n A) :
    Agree g h (A.map (SFT.postFunctor Y.π)) := by
  suffices State (fibreDG y) (total Y) (relDG y) g h n A from
    Agree.iso (totalIso Y _).symm this.agree
  induction a with
  | zero _ _ z => exact .zero (z.fibre s y) (z.tot s) (z.rel s y)
  | replace f _ e i =>
    have z := (UEquiv.cone_zero _).mp e
    exact .replace f i (z.fibre s y) (z.tot s) (z.rel s y)
  | step f _ c i =>
    have b := c.grade y hy hg tg
    have b' := c.grade y hy hh th
    exact .step hg hh (row s y) f i b.pure b.fixed b'.fixed b.rel
      (agreeRel y hy loop b.rel (b.fixed.both b'.fixed) (b.cobar (by omega)))

omit [BettiExcision] [AlgebraicGeometry.IsReduced Y.X]

lemma single_agree
    (hy : Pure s 1 (pair y)) (loop : ∀ u, Agree g h (Cobar.path y y u)) :
    Agree g h (single Y) := by
  have a : Agree g h (pair y) :=
    Agree.iso (relBase y).symm (agreeRel y hy loop
      (hy.iso (relBase y)) (Agree.iso (fibreBase y) (Fixed.unit.both Fixed.unit))
      (bar_base s y (by decide)))
  intro i x
  by_cases hi : i = 1
  · obtain ⟨t,rfl⟩ := surjEx (exact_in_res s (singleMap y) i) (pure_unit s (by omega)) x
    rw [act_res, act_res, a]
  · apply injEx (exact_in_res s (singleMap y) i) (hy hi)
    rw [← act_res, ← act_res]
    exact (Fixed.unit.both Fixed.unit) _ _

lemma loop_agree
    (hy : Pure s 1 (pair y)) (u : ℕ)
    (loop : ∀ x, act g (Cobar.path y y u) 0 x = act h _ _ x) :
    Agree g h (Cobar.path y y u) := by
  intro i x
  by_cases hi : i = 0
  · subst i
    exact loop x
  · exact (pureLoop s y hy u hi).elim ..

lemma loop_agree_raw
    (hy : Pure s 1 (pair y)) (u : ℕ)
    (loop : ∀ x, act g (Cobar.Raw.cell y y u) 0 x = act h _ _ x) :
    Agree g h (Cobar.path y y u) := by
  apply loop_agree y hy
  intro x
  rw [← res_id s x, res_homotopic s (Cobar.raw_retract y y u),
    res_comp, act_res, act_res h (Cobar.toRaw ..), loop]

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
