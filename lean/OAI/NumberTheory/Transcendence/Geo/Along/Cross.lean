module

public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Geo.Along.Prod
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS

/-!
# Cartesian comparison of cell products

For F a functor of cartesian monoidal categories, `Cell.prodCompare F A B`
is the arrow from `(A ⊗ B).map F` to `A.map F ⊗ B.map F` induced by
`CartesianMonoidalCategory.prodComparison` at the vertices.

Also the compatibility of external products for `Along` between cells
of schemes over different bases.

* `Cell.prodCompare`; `prodCompare_eq_mapMu` if the functor is monoidal;
  `prodCompare_bch`, `prodCompare_post`.
* `Cx.PairingF.cell_cross_map`, `Cell.mapS_crossS`.
* `Cx.PairingF.Maps.along_cross`, `Cell.Along.pullS_crossS`, `Cell.Along.pullB_crossB`.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence


attribute [local simp] Cell.monoidal_tensor_obj Cell.functor_comp_obj Cell.functor_prod_obj

section

variable {C D E : Type*}
  [Category* C] [CartesianMonoidalCategory C] [Category* D] [CartesianMonoidalCategory D]
  [Category* E] [CartesianMonoidalCategory E]
  (F : C ⥤ D) (A B : Cell C)

namespace Cell

local notation "T" => MonoidalCategory.tensor

def prodCompareNat : T C ⋙ F ⟶ (F.prod F) ⋙ T D where
  app X := prodComparison F X.1 X.2
  naturality _ _ f := prodComparison_natural F f.1 f.2

def prodCompare : (A ⊗ B).map F ⟶ A.map F ⊗ B.map F :=
  (mapTensorIso (T C) F A B).hom ≫
    tensorTrans A B (prodCompareNat F) ≫
    (tensorMapMapIso F F (T D) A B).inv

lemma prodCompare_spot (i j) :
    (prodCompare F A B).Spot (i,j) (i,j) (of (prodComparison F (A.X i) (B.X j))) :=
  ((mapTensorIso_hom_spot (T C) F A B _).comp
    ((tensorTrans_spot A B (prodCompareNat F) _).comp
      (tensorMapMapIso_inv_spot F F (T D) A B _))).congr (by simp; rfl)

variable {A B} in
@[reassoc] lemma prodCompare_naturality {A' B' : Cell C} (f : A ⟶ A') (g : B ⟶ B') :
    mapMap F (f ⊗ₘ g) ≫ prodCompare F A' B' =
      prodCompare F A B ≫ (mapMap F f ⊗ₘ mapMap F g) := by
  simp only [prodCompare, tensorObj_def, tensorHom_eq]
  rw [mapTensorIso_naturality_assoc, tensorTrans_naturality_assoc,
    ← cancel_mono (tensorMapMapIso F F (T D) A' B').hom]
  simp [tensorMapMapIso_naturality]

lemma prodCompare_eq_mapMu [F.Monoidal] :
    prodCompare F A B = (mapMu F A B).inv := by
  ext ⟨i,j⟩
  exact (prodCompare_spot F A B i j).compare (mapMu_inv_spot F A B i j)
    (by rw [Functor.OplaxMonoidal.δ_of_cartesianMonoidalCategory]) _

lemma isIso_prodCompare [∀ X Y, IsIso (prodComparison F X Y)] :
    IsIso (prodCompare F A B) := by
  have (p : C × C) : IsIso ((prodCompareNat F).app p) :=
    inferInstanceAs (IsIso (prodComparison F p.1 p.2))
  have : IsIso (prodCompareNat F) := NatIso.isIso_of_isIso_app _
  unfold prodCompare
  infer_instance

lemma prodCompare_comp (G : D ⥤ E) :
    prodCompare (F ⋙ G) A B =
      ((A ⊗ B).mapCompIso F G).hom ≫ mapMap G (prodCompare F A B) ≫
        prodCompare G (A.map F) (B.map F) ≫
          ((A.mapCompIso F G).inv ⊗ₘ (B.mapCompIso F G).inv) := by
  ext ⟨i,j⟩
  exact (prodCompare_spot (F ⋙ G) A B i j).compare
    (((A ⊗ B).mapCompIso_hom_spot F G _).comp
      (((prodCompare_spot F A B i j).map G).comp
        ((prodCompare_spot G (A.map F) (B.map F) i j).comp
          ((A.mapCompIso_inv_spot F G i).tensorHom (B.mapCompIso_inv_spot F G j)))))
    (by simp [prodComparison_comp]) _


lemma prodCompare_id :
    prodCompare (𝟭 C) A B =
      (A ⊗ B).mapIdIso.hom ≫ (A.mapIdIso.inv ⊗ₘ B.mapIdIso.inv) := by
  ext ⟨i,j⟩
  exact (prodCompare_spot (𝟭 C) A B i j).compare
    (((A ⊗ B).mapIdIso_hom_spot _).comp
      ((A.mapIdIso_inv_spot i).tensorHom (B.mapIdIso_inv_spot j)))
    (by simp [prodComparison_id]) _

variable {F} in
@[reassoc] lemma prodCompare_nat {G : C ⥤ D} (τ : F ⟶ G) :
    (A ⊗ B).mapTrans τ ≫ prodCompare G A B =
      prodCompare F A B ≫ (A.mapTrans τ ⊗ₘ B.mapTrans τ) := by
  ext ⟨i,j⟩
  refine (((A ⊗ B).mapTrans_spot τ _).comp (prodCompare_spot G A B i j)).compare
    ((prodCompare_spot F A B i j).comp
      ((A.mapTrans_spot τ i).tensorHom (B.mapTrans_spot τ j))) ?_ _
  simp
  exact congrArg of (hom_ext _ _ (by simp) (by simp))

end Cell

namespace Cx.PairingF

variable {P : Dᵒᵖ ⥤ Cx} {Q : Dᵒᵖ ⥤ Cx} {R : Dᵒᵖ ⥤ Cx}

lemma cell_cross_map (p : PairingF P Q R) :
    (p.cross.cell (A.map F) (B.map F)).Maps
      ((p.whisker F.op).cross.cell A B)
      (A.cohMapIso F P).hom (B.cohMapIso F Q).hom
      (((A ⊗ B).cohMapIso F R).hom.comp (Cell.pull R (Cell.prodCompare F A B))) := by
  intro i j k h x y
  ext ⟨a,b⟩ r
  simp [(Cell.prodCompare_spot F A B a b).toRow.val_pull,
    Cross.val_cell, whisker_cross_app, prodComparison]

variable {P' : Cᵒᵖ ⥤ Cx} {Q' : Cᵒᵖ ⥤ Cx} {R' : Cᵒᵖ ⥤ Cx}

lemma Maps.cell_cross_forward
    {p : PairingF P Q R} {q : PairingF P' Q' R'}
    {a : NatX P' (F.op ⋙ P)} {b : NatX Q' (F.op ⋙ Q)} {c : NatX R' (F.op ⋙ R)}
    (m : q.Maps (p.whisker F.op) a b c) :
    (q.cross.cell A B).Maps
      ((p.cross.cell (A.map F) (B.map F)).post (Cell.pull R (Cell.prodCompare F A B)))
      (A.cohAlong F a) (B.cohAlong F b) ((A ⊗ B).cohAlong F c) := by
  intro i j k h x y
  have e := cell_cross_map F A B p h
    ((A.cohAlong F a).f i x) ((B.cohAlong F b).f j y)
  exact congrArg (((A ⊗ B).cohMapIso F R).inv.f k) ((m.cross.cell h x y).trans e.symm)

end Cx.PairingF

namespace Cell

variable {A B} (K : D ⥤ TopCat.{0}) (R : Type) [CommRing R]
  {i j k : ℤ} (h : i+j=k)

lemma mapS_crossS (x : (A.map F).HS K R i) (y : (B.map F).HS K R j) :
    (A ⊗ B).mapS F K R k
      (pullS K R k (prodCompare F A B) (crossS K R h x y)) =
      crossS (F ⋙ K) R h (A.mapS F K R i x) (B.mapS F K R j y) := by
  have e := (Betti.viaCup K (AddMonoidHom.mul : R →+ R →+ R)).cell_cross_map F A B
  have t := e.H h x y
  rw [Cx.Hom.comp_H] at t
  exact t

lemma mapS_symm_crossS (x : A.HS (F ⋙ K) R i) (y : B.HS (F ⋙ K) R j) :
    ((A ⊗ B).mapS F K R k).symm (crossS (F ⋙ K) R h x y) =
      pullS K R k (prodCompare F A B)
        (crossS K R h ((A.mapS F K R i).symm x) ((B.mapS F K R j).symm y)) := by
  apply ((A ⊗ B).mapS F K R k).injective
  rw [mapS_crossS]
  simp

lemma mapS_crossS_monoidal [F.Monoidal]
    (x : (A.map F).HS K R i) (y : (B.map F).HS K R j) :
    (A ⊗ B).mapS F K R k
      (pullS K R k (mapMu F A B).inv (crossS K R h x y)) =
      crossS (F ⋙ K) R h (A.mapS F K R i x) (B.mapS F K R j y) := by
  rw [← prodCompare_eq_mapMu, mapS_crossS]

end Cell
end
end OAI.NumberTheory.Transcendence

/-! ## SFT comparisons -/

attribute [local implicit_reducible] SFT.prodFunctor SFT.baseChangeFunctor SFT.postFunctor SFT.forget

universe u
section
variable {S T : Scheme.{u}} (u : S ⟶ T)

namespace AlgebraicGeometry.SFT

lemma prodComparison_baseChangeFunctor (X Y : SFT T) :
    prodComparison (baseChangeFunctor u) X Y = (baseChangeProdIso X Y u).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [prodComparison_fst]; exact (baseChangeProdIso_hom_fst X Y u).symm
  · rw [prodComparison_snd]; exact (baseChangeProdIso_hom_snd X Y u).symm

lemma prodComparison_postFunctor [IsSFT u] (X Y : SFT S) :
    prodComparison (postFunctor u) X Y = pair ((fst X Y).post u) ((snd X Y).post u) := rfl

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell

open SFT (baseChangeFunctor postFunctor)

lemma prodCompare_bch (B B' : Cell (SFT T)) :
    prodCompare (baseChangeFunctor u) B B' = (B.bchProdIso B' u).hom := by
  ext ⟨i,j⟩
  exact (prodCompare_spot (baseChangeFunctor u) B B' i j).compare
    (B.bchProdIso_hom_spot B' u _) (by rw [SFT.prodComparison_baseChangeFunctor]) _

attribute [local simp] SFT.tensorObj_prod SFT.prodFunctor_obj'
  monoidal_tensor_obj SFT.postFunctor_obj' SFT.forget_obj'

lemma prodCompare_post [IsSFT u] (A A' : Cell (SFT S)) :
    prodCompare (postFunctor u) A A' = postProd u A A' := by
  refine Along.vertDesc_unique ((A.toPost u).prod (A'.toPost u)) _ ?_
  ext ⟨i,j⟩
  refine (((A.prodCell A').toPost_base_spot u (i,j)).comp
    ((prodCompare_spot (postFunctor u) A A' i j).map (SFT.forget T))).compare
    (Along.prod_base_spot (p := (prodComparison (postFunctor u) (A.X i) (A'.X j)).hom)
      (A.toPost_base_spot u i) (A'.toPost_base_spot u j) ?_ ?_) ?_ _
  all_goals simp [SFT.prodComparison_postFunctor]

variable {u} in
lemma Along.comm_cartAlong_prodCompare
    {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {F : C ⥤ SFT S} {G : C ⥤ SFT T}
    (c : SFT.CartNat u F G) (M N : Cell C) :
    ((M ⊗ N).cartAlong c).Comm ((M.cartAlong c).prod (N.cartAlong c))
      (prodCompare F M N) (prodCompare G M N) := by
  rw [Along.comm_iff_base]
  ext ⟨i,j⟩
  refine (((prodCompare_spot F M N i j).map (SFT.forget S)).comp
    (Along.prod_base_spot_cart (M.cartAlong_base_spot c i) (N.cartAlong_base_spot c j))).compare
    (((M ⊗ N).cartAlong_base_spot c _).comp
      ((prodCompare_spot G M N i j).map (SFT.forget T))) ?_ _
  simp [prodComparison, SFT.lift_prod]
  exact congrArg of (((c.comm _).pair (c.comm _)).eq)

end OAI.NumberTheory.Transcendence.Cell
end

/-! ## Compatibility with Along-pullback -/

namespace OAI.NumberTheory.Transcendence
open SFT (baseChangeFunctor)

section
variable {S T : Scheme.{u}} {u : S ⟶ T}
  {A A' : Cell (SFT S)} {B B' : Cell (SFT T)}

namespace Cx.PairingF

lemma Maps.along_cross
    {P : (SFT S)ᵒᵖ ⥤ Cx} {P' : (SFT S)ᵒᵖ ⥤ Cx} {R : (SFT S)ᵒᵖ ⥤ Cx}
    {Q : (SFT T)ᵒᵖ ⥤ Cx} {Q' : (SFT T)ᵒᵖ ⥤ Cx} {W : (SFT T)ᵒᵖ ⥤ Cx}
    {p : PairingF P P' R} {q : PairingF Q Q' W}
    {α : NatX Q ((baseChangeFunctor u).op ⋙ P)}
    {β : NatX Q' ((baseChangeFunctor u).op ⋙ P')}
    {γ : NatX W ((baseChangeFunctor u).op ⋙ R)}
    (m : q.Maps (p.whisker (baseChangeFunctor u).op) α β γ)
    (f : Cell.Along A B u) (f' : Cell.Along A' B' u) :
    (q.cross.cell B B').Maps (p.cross.cell A A') (f.pull α) (f'.pull β)
      ((f.prod f').pull γ) :=
  Cell.Along.pull_prod p.cross q.cross f f' α β γ fun X Y =>
    m.cross_along (baseChangeFunctor u) X Y _ (by
      rw [← prodComparison, SFT.prodComparison_baseChangeFunctor]
      exact (SFT.baseChangeProdIso X Y u).inv_hom_id)

end Cx.PairingF

namespace Cell.Along

variable (R : Type) [CommRing R] {i j k : ℤ} (h : i+j=k)
variable {F : SFT S ⥤ TopCat.{0}} {G : SFT T ⥤ TopCat.{0}}
  (τ : baseChangeFunctor u ⋙ F ⟶ G)

lemma pullS_crossS (f : Along A B u) (f' : Along A' B' u)
    (x : B.HS G R i) (y : B'.HS G R j) :
    (f.prod f').pullS R k τ (crossS G R h x y) =
      crossS F R h (f.pullS R i τ x) (f'.pullS R j τ y) :=
  (Cx.PairingF.Maps.along_cross
    (p := Betti.viaCup F (AddMonoidHom.mul : R →+ R →+ R))
    (Betti.viaCup_pull _ τ) f f').H h x y

lemma pullS_bc_crossS (x : B.HS G R i) (y : B'.HS G R j) :
    ((B.prodCell B').bc u).pullS R k τ (crossS G R h x y) =
      Cell.pullS F R k (B.bchProdIso B' u).hom (crossS F R h
        ((B.bc u).pullS R i τ x) ((B'.bc u).pullS R j τ y)) := by
  rw [← pullS_crossS, prod_bc, pullS_lcomp]
  rw [← Cell.pullS_comp_apply, Iso.hom_inv_id, Cell.pullS_id]
  rfl

lemma pullS_toPost_crossS [IsSFT u]
    (x : (A.post u).HS G R i) (y : (A'.post u).HS G R j) :
    ((A.prodCell A').toPost u).pullS R k τ
        (Cell.pullS G R k (postProd u A A') (crossS G R h x y)) =
      crossS F R h ((A.toPost u).pullS R i τ x) ((A'.toPost u).pullS R j τ y) := by
  rw [← pullS_rcomp, toPost_postProd, pullS_crossS]

end Cell.Along
end

namespace Cell.Along

variable {S T : Scheme.{0}} {u : S ⟶ T} {s : S.pt ℂ} {t : T.pt ℂ}
  {A A' : Cell (SFT S)} {B B' : Cell (SFT T)}
variable (R : Type) [CommRing R] {i j k : ℤ} (h : i+j=k) (e : u.pt s = t)

lemma pullB_crossB (f : Along A B u) (f' : Along A' B' u)
    (x : B.HB t R i) (y : B'.HB t R j) :
    (f.prod f').pullB R k e (crossB t R h x y) =
      crossB s R h (f.pullB R i e x) (f'.pullB R j e y) :=
  pullS_crossS R h (SFT.anBC u e) f f' x y

lemma pullB_bc_crossB (x : B.HB t R i) (y : B'.HB t R j) :
    ((B.prodCell B').bc u).pullB R k e (crossB t R h x y) =
      Cell.pullB s R k (B.bchProdIso B' u).hom (crossB s R h
        ((B.bc u).pullB R i e x) ((B'.bc u).pullB R j e y)) :=
  pullS_bc_crossS R h (SFT.anBC u e) x y

lemma pullB_toPost_crossB [IsSFT u]
    (x : (A.post u).HB t R i) (y : (A'.post u).HB t R j) :
    ((A.prodCell A').toPost u).pullB R k e
        (Cell.pullB t R k (postProd u A A') (crossB t R h x y)) =
      crossB s R h ((A.toPost u).pullB R i e x) ((A'.toPost u).pullB R j e y) :=
  pullS_toPost_crossS R h (SFT.anBC u e) x y

end Cell.Along
end OAI.NumberTheory.Transcendence
