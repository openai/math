module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegrePointSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.AffineCurves
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.QGeometry
public import OAI.NumberTheory.Transcendence.Geo.Betti.ProjectiveCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Betti
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Slant

import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreBeacon
import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreLinear
import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreRelative
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish
import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveGeometry
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreCurve

/-!
# Vertical bundles

A cell whose ground is constant at Y has a linear diagram over Y. Its
test cone has the same property. Freezing this data vertically permits
passage to an open in Y and application of cutting.

For an affine curve Y, shrinking thus gives a controlled model of the
test cone, so by relative cobar, gauge agreement there follows from
agreement on loop objects. Shrinking still detects ground cohomology,
since taking ground gives a tensor product of Y and a constant complex
and restriction along a dense open in Y is injective on cohomology.
This provides exactly the detection hypothesis for the beacon argument.

Ends in the path detection assembly step.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry PSpace Matrix LB Cell MonoidalCategory

variable {k : Type} [Field k]

/-- PMat with decidable equality included among the data. -/
structure Vert (Y : SchFT k) where
  idx : Type
  [fin : Fintype idx]
  [dec : DecidableEq idx]

attribute [instance] Vert.fin Vert.dec

variable {Y X : SchFT k}

namespace Vert

abbrev pm (A : Vert Y) : PMat (funcs Y) := ⟨A.idx⟩

instance : Category (Vert Y) where
  Hom A B := A.pm ⟶ B.pm
  id _ := 𝟙 _
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

variable (Y) in
@[implicit_reducible]
def forget : Vert Y ⥤ PMat (funcs Y) where
  obj := pm
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {A B C : Vert Y}

abbrev mat (f : A ⟶ B) : Matrix B.idx A.idx (funcs Y) := PMat.Hom.mat f
lemma id_mat (A : Vert Y) : mat (𝟙 A) = 1 := PMat.id_mat _
lemma comp_mat (f : A ⟶ B) (g : B ⟶ C) :
    mat (f ≫ g) = mat g * mat f := rfl

lemma ext {f g : A ⟶ B} (e : mat f = mat g) : f = g := PMat.Hom.ext e

@[implicit_reducible]
def eval (u : X ⟶ Y) : Vert Y ⥤ LB k where
  obj A := ⟨X, A.idx⟩
  map f := ⟨𝟙 _, (mat f).map (funMap u), (PMat.Hom.split f).map _⟩
  map_id A := LB.Hom.ext rfl (by
    change (mat (𝟙 A)).map (funMap u) = 1
    rw [id_mat]; simp)
  map_comp f g := LB.Hom.ext (Category.id_comp _).symm (Matrix.map_mul ..)

def toId (u : X ⟶ Y) : eval u ⟶ eval (𝟙 Y) where
  app A := ⟨u, (1 : Matrix A.idx A.idx (funcs X)), MatInj.one⟩
  naturality A B f := LB.Hom.ext
    ((Category.id_comp _).trans (Category.comp_id _).symm) (by
      change (1 : Matrix B.idx B.idx (funcs X)) * (mat f).map (funMap u) =
        (mat f).map (funMap u) * (1 : Matrix A.idx A.idx (funcs X))
      rw [Matrix.one_mul, Matrix.mul_one])

variable (Y) (ι : Type) [Fintype ι] [DecidableEq ι]

@[implicit_reducible]
def big : Vert Y ⥤ Vert Y where
  obj A := ⟨A.idx ⊕ ι⟩
  map f := ⟨grow ι (mat f), grow_inj ι (PMat.Hom.split f)⟩
  map_id A := ext (by
    refine Eq.trans ?_ (id_mat _).symm
    change grow ι (mat (𝟙 A)) = 1
    rw [id_mat,grow_one])
  map_comp _ _ := ext (grow_mul ..)

@[implicit_reducible]
def extra : Vert Y ⥤ Vert Y where
  obj _ := ⟨ι⟩
  map _ := ⟨1, MatInj.one⟩
  map_id _ := ext (id_mat (⟨ι⟩ : Vert Y)).symm
  map_comp _ _ := ext (Matrix.one_mul _).symm

def enter : 𝟭 _ ⟶ big Y ι where
  app A := ⟨embMat _ .inl, embMat_inj (Function.Embedding.inl : A.idx ↪ A.idx ⊕ ι)⟩
  naturality _ _ f := ext (grow_inl ι (mat f)).symm

def attach : extra Y ι ⟶ big Y ι where
  app A := ⟨embMat _ .inr, embMat_inj (Function.Embedding.inr : ι ↪ A.idx ⊕ ι)⟩
  naturality _ _ f := ext ((Matrix.mul_one _).trans (grow_inr ι (mat f)).symm)

variable {Y}

def bigIso (u : X ⟶ Y) :
    big Y ι ⋙ eval u ≅ eval u ⋙ up k ι :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    simp only [Iso.refl_hom]
    erw [Category.id_comp, Category.comp_id]
    exact LB.Hom.ext rfl (map_grow ι (mat f) (funMap u)))

def extraIso (u : X ⟶ Y) :
    extra Y ι ⋙ eval u ≅ eval u ⋙ (base k ⋙ plain k ι) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    simp only [Iso.refl_hom]
    erw [Category.id_comp, Category.comp_id]
    refine LB.Hom.ext rfl ?_
    change (1 : Matrix ι ι _).map (funMap u) = 1
    simp)

variable (D : Cell (Vert Y)) (u : X ⟶ Y)

abbrev atCell : BundleCell k := D.map (eval u)

def enterMap : D ⟶ D.map (big Y ι) :=
  D.mapIdIso.inv ≫ D.mapTrans (enter Y ι)

abbrev sideMap := D.mapTrans (attach Y ι)

def bigEval : atCell (D.map (big Y ι)) u ≅ high ι (atCell D u) :=
  (D.mapCompIso _ _).symm ≪≫ D.mapNatIso (bigIso ι u) ≪≫ D.mapCompIso _ _

def extraEval : atCell (D.map (extra Y ι)) u ≅ trivialize ι (ground (atCell D u)) :=
  (D.mapCompIso _ _).symm ≪≫ D.mapNatIso (extraIso ι u) ≪≫ D.mapCompIso _ _ ≪≫
    (atCell D u).mapCompIso _ _

lemma big_entry (i) : Entry (bigEval ι D u).hom i i (𝟙 _) := by
  refine ((Entry.compIsoInv D (big Y ι) (eval u) i).comp
    ((Entry.trans D (bigIso ι u).hom i).comp
      (Entry.compIso D (eval u) (up k ι) i))).cong ?_
  erw [Category.id_comp, Category.comp_id]
  rfl

lemma extra_entry (i) : Entry (extraEval ι D u).hom i i (𝟙 _) := by
  refine ((Entry.compIsoInv D (extra Y ι) (eval u) i).comp
    ((Entry.trans D (extraIso ι u).hom i).comp
      ((Entry.compIso D (eval u) (base k ⋙ plain k ι) i).comp
        (Entry.compIso (atCell D u) (base k) (plain k ι) i)))).cong ?_
  erw [Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

lemma enter_eval :
    mapMap (eval u) (enterMap ι D) ≫ (bigEval ι D u).hom = enterHigh ι (atCell D u) := by
  refine Cell.Hom.ext fun i j =>
    ((((Entry.idIsoInv D i).comp (Entry.trans D (enter Y ι) i)).map (eval u)).comp
      (big_entry ι D u i)).same (enterHigh_entry ι (atCell D u) i) j ?_
  erw [Category.id_comp, Category.comp_id]
  exact LB.Hom.ext rfl (map_embMat (funMap u) .inl)

lemma attach_eval :
    (extraEval ι D u).hom ≫ side ι (atCell D u) =
      mapMap (eval u) (sideMap ι D) ≫ (bigEval ι D u).hom := by
  refine Cell.Hom.ext fun i j =>
    ((extra_entry ι D u i).comp (side_entry ι (atCell D u) i)).same
      (((Entry.trans D (attach Y ι) i).map (eval u)).comp (big_entry ι D u i)) j ?_
  erw [Category.id_comp, Category.comp_id]
  symm
  exact LB.Hom.ext rfl (map_embMat (funMap u) .inr)

abbrev test (d : ℕ) :=
  cone (enterMap (Fin d) D ≫ inCone (sideMap (Fin d) D))

def testIso (d : ℕ) :
    atCell (test D d) u ≅ TestCore d (atCell D u) :=
  mapConeIso _ _ ≪≫ coneIso _ _ (Iso.refl _)
    (mapConeIso _ _ ≪≫ coneIso _ _ _ _ (attach_eval (Fin d) D u))
    (by
      rw [Iso.refl_hom, Category.id_comp, Iso.trans_hom, coneIso_hom,
        mapMap_comp, Category.assoc, map_inCone_assoc, inCone_coneMap,
        ← Category.assoc, enter_eval]
      rfl)

def projNat :
    eval u ⋙ proj k ≅ forget Y ⋙ PMat.proj X.X (funMap u) ⋙ SFT.postFunctor X.π :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    simp only [Iso.refl_hom]
    erw [Category.id_comp, Category.comp_id]
    rw [Functor.comp_map]
    apply SFT.Hom.ext
    rw [proj_map_hom]
    erw [relCart_id B.idx X.X]
    exact Category.comp_id _)

def projIso : project (atCell D u) ≅
    ((D.map (forget Y)).map (PMat.proj X.X (funMap u))).map (SFT.postFunctor X.π) :=
  (D.mapCompIso _ _).symm ≪≫ D.mapNatIso (projNat u) ≪≫ D.mapCompIso _ _ ≪≫
    (D.map (forget Y)).mapCompIso _ _

abbrev point (Y : SchFT k) : Vert Y ⥤ SchFT k :=
  (Functor.const _).obj (𝟙_ _)

abbrev rightX (X : SchFT k) := Prod.sectL (SchFT k) X ⋙ MonoidalCategory.tensor _

def groundNat :
    point Y ⋙ rightX X ≅ eval u ⋙ base k :=
  NatIso.ofComponents (fun _ => λ_ X) (by
    intro A B f
    change (𝟙 _ ⊗ₘ 𝟙 X) ≫ (λ_ X).hom = (λ_ X).hom ≫ 𝟙 X
    simp)

abbrev shape := D.map (point Y)

def groundIso : shape D ⊗ Cell.single X ≅ ground (atCell D u) :=
  tensorSingleRight (MonoidalCategory.tensor _) _ _ ≪≫
    (D.mapCompIso _ _).symm ≪≫ D.mapNatIso (groundNat u) ≪≫ D.mapCompIso _ _

lemma ground_entry (i) : Entry (groundIso D u).hom (i,()) i (λ_ X).hom := by
  have h := tensorSingleRight_hom_spot (MonoidalCategory.tensor _) (shape D) X i
  refine (Entry.comp h.toRow ((Entry.compIsoInv D (point Y) (rightX X) i).comp
    ((Entry.trans D (groundNat u).hom i).comp (Entry.compIso D (eval u) (base k) i)))).cong ?_
  erw [Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

def restrictMap : atCell D u ⟶ atCell D (𝟙 Y) :=
  D.mapTrans (toId u)

lemma ground_restrict :
    (groundIso D u).hom ≫ groundMap (restrictMap D u) =
      (𝟙 _ ⊗ₘ singleMap u) ≫ (groundIso D (𝟙 Y)).hom := by
  apply Cell.Hom.ext
  rintro ⟨i,⟨⟩⟩ j
  refine ((ground_entry D u i).comp ((Entry.trans D (toId u) i).map (base k))).same
    (((Entry.id (M := shape D) i).tensor (Entry.singleMap u)).comp
      (ground_entry D (𝟙 Y) i)) j ?_
  change (λ_ X).hom ≫ u = (𝟙 _ ⊗ₘ u) ≫ (λ_ Y).hom
  simp

open Function

lemma inject [KunB] (s : k →+* ℂ) (hu : ∀ i, Injective (pb s i u)) (i) :
    Injective (resG s i (restrictMap D u)) := by
  have inj : Injective (res s i (𝟙 (shape D) ⊗ₘ singleMap u)) :=
    pullB_tensorHom_injective _ _ _ _
      (fun j => (res_iso s (Iso.refl (shape D)) j).1) hu i
  intro a b e
  apply (res_iso s (groundIso D (𝟙 Y)) i).1
  apply inj
  rw [← res_comp, ← res_comp, ← ground_restrict, res_comp, res_comp, e]

variable (s : k →+* ℂ) [HBFinite]

lemma detected [AlgebraicGeometry.IsIntegral Y.X] [Infinite k] [KunB] (d r : ℕ)
    (rnk : ∀ i, Fintype.card (D.X i).idx = r) (nn : ∀ i, 0 ≤ D.deg i) :
    ∃ (X : SchFT k) (i : X ⟶ Y), IsAffine X.X ∧ Nonempty X.X ∧ IsOpenImmersion i.hom ∧
    ((∀ j, Injective (pb s j i)) →
    ∀ (g h : Gauge s),
    (∀ (A : Cell (SFT X.X)) (n), Controlled n A → Agree g h (A.map (SFT.postFunctor X.π))) →
    Detected g h d r (atCell D (𝟙 Y))) := by
  let j : k →+* Γ(Y.X, ⊤) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.π.appTop).hom
  have : Infinite Γ(Y.X, ⊤) := Infinite.of_injective j j.injective
  obtain ⟨U,hU,ne,n,hc⟩ := linear_open Y.X ((test D d).map (forget Y))
  have aff : IsAffine U.toScheme := hU
  have : IsSFT U.ι := ⟨⟩
  let X : SchFT k := ⟨U, U.ι ≫ Y.π⟩
  let i : X ⟶ Y := ⟨U.ι,rfl⟩
  refine ⟨X,i,aff,ne,inferInstanceAs (IsOpenImmersion U.ι),?_⟩
  intro hinj g h ha
  refine ⟨atCell D i, restrictMap D i, rnk, nn, inject D i s hinj, ?_⟩
  exact Agree.iso (Cell.mapIso (proj k) (testIso D i d).symm)
    (Agree.iso (projIso _ i) (ha _ n hc))

end Vert

variable (ι : Type) [Fintype ι] [DecidableEq ι]

@[implicit_reducible]
def loopVertical (Y : SmFT k) :
    SingleObj (GL ι (BMat.Func Y)) ⥤ Vert Y.toSFT where
  obj _ := ⟨ι⟩
  map f :=
    let g : GL ι (BMat.Func Y) := f
    ⟨g.val, MatInj.of_left _ g.inv_val⟩
  map_id _ := Vert.ext (Vert.id_mat (⟨ι⟩ : Vert Y.toSFT)).symm
  map_comp _ _ := rfl

variable {ι}

def deployIso {Y : SmFT k} (S : LoopCell Y ι) :
    Vert.atCell (S.map (loopVertical ι Y)) (𝟙 _) ≅ bundle (deploy S) :=
  (S.mapCompIso (loopVertical ι Y) (Vert.eval _)).symm ≪≫
    S.mapCompIso (BMat.single _ _) (ofB _ _)

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry Cell Curves

namespace Finish

open Function

variable [HBFinite] [AffineCurves] {Y : SchFT qbar}
variable [QConnectivity] [QDimension]

omit [HBFinite] [AffineCurves] in
lemma integral (hy : IsCurve Y) : AlgebraicGeometry.IsIntegral Y.X := by
  have := hy.irred
  have := hy.smooth
  have := Smooth.isReduced Y.π
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable [KunB] {g h : Gauge s}

omit [QConnectivity] [QDimension] in
lemma pointed (hy : IsCurve Y) [IsAffine Y.X] {y : SFT.base (Sp qbar) ⟶ Y}
    (loop : LoopAgreement g h y) :
    Pure s 1 (pair y) ∧ ∀ m, Agree g h (Cobar.path y y m) := by
  have p := pair_pure hy y
  exact ⟨p, fun m => loop_agree y p m (fun x =>
    LinearMap.congr_fun ((act_eq g h _ _).mp (loop m)) x)⟩

open Pretriangulated

lemma detect [BettiExcision] [DAgm.BettiDescent]
    (r : Betti.ProjectiveRanks) (c : Betti.ProjectiveCup) (sl : DAK.Slant)
    (n : ℕ) (hn : 2 ≤ n) (Y : SmFT qbar) (hy : IsCurve Y.toSFT) [IsAffine Y.X]
    (f : mot ((Cell.single Y).shift (2*n-2)) ⟶ TW qbar n) :
    ∃ (X : SchFT qbar) (u : X ⟶ Y.toSFT),
    IsCurve X ∧ IsAffine X.X ∧ IsOpenImmersion u.hom ∧
    ∀ (g h : Gauge s), g*g = 1 → h*h = 1 → g.chi = 1 → h.chi = 1 →
    ∀ x : SFT.base (Sp qbar) ⟶ X, LoopAgreement g h x →
    ∀ {Z : DAgm qbar} (a : _ ⟶ Z) b, Triangle.mk f a b ∈ distTriang (DAgm qbar) →
    ∀ i, g.act (Z.cell.map (SmFT.forget qbar)) i = h.act _ _ := by
  obtain ⟨p⟩ := hyper_exists s r c
  obtain ⟨d,t,S,nn,test⟩ := agree_twist sl p Y n (2*n-2) (by omega) (by omega) f
  have := integral hy
  obtain ⟨X,u,aff,ne,op,det⟩ := Vert.detected (S.map (loopVertical _ Y)) s d
    (Fintype.card (KTheory.Stable.Rows t)) (fun _ => rfl) nn
  have hx := hy.of_open u
  have := integral hx
  have inj (i) : Injective (pb s i u) := by
    have := hx.conn
    by_cases hi : i = 1
    · subst i; exact one_inj hy u
    · exact nonone_inj hy u hi
  refine ⟨X,u,hx,aff,op,?_⟩
  intro g h gg hh tg th x loop Z a b ht i
  obtain ⟨q,l⟩ := pointed hx loop
  refine (act_eq g h _ _).mpr (LinearMap.ext (test ?_ g h tg th ?_ ?_ a b ht i))
  · intro j hj
    refine Cell.vanish (P := Betti.via (SFT.anFunctor (Sp.pt s)) ℂ)
      (ground (bundle (deploy S))) fun l => ?_
    have hl := hj l
    let i := j - (ground (bundle (deploy S))).deg l
    have eq : i = j - S.deg l := rfl
    have : Subsingleton (H s (single Y.toSFT) i) :=
      outside hy (by omega) (by omega)
    exact (ordinary s Y.toSFT i).surjective.subsingleton
  · intro j t
    apply inj j
    unfold pb
    rw [← act_res, ← act_res]
    exact single_agree x q l _ _
  · exact Detected.iso (deployIso S)
      (det inj g h (fun _ _ hc => hc.agree x q gg hh tg th l))

end Finish

public theorem PathDetectsTwist.assemblyStep
    [HBFinite] [AffineCurves] [QConnectivity] [QDimension]
    [KunB] [BettiExcision] [DAgm.BettiDescent]
    (r : Betti.ProjectiveRanks) (c : Betti.ProjectiveCup)
    (sl : DAK.Slant) : PathDetectsTwist := by
  intro g h gg hh tg th loop n hn Y hy aff f Z a b ht i
  obtain ⟨X,_,hx,ax,_,k⟩ := Finish.detect r c sl n hn Y hy f
  have := hx.infinite_sections
  let x : SFT.base (Sp qbar) ⟶ X := Classical.ofNonempty
  exact k g h gg hh tg th x (loop X hx ax x) a b ht i

public theorem PointDetection.assemblyStep
    [HBFinite] [AffineCurves] [QConnectivity] [QDimension]
    [KunB] [BettiExcision] [DAgm.BettiDescent]
    (r : Betti.ProjectiveRanks) (c : Betti.ProjectiveCup)
    (sl : DAK.Slant) (fill : LoopFill) : PointDetection where
  fill := fill
  curve hx _ _ _ _ loop i := by
    obtain ⟨p,l⟩ := Finish.pointed hx loop
    exact (Finish.act_eq _ _ _ _).mpr (LinearMap.ext (single_agree _ p l i))
  twist n hn Y hy _ f := by
    obtain ⟨X,u,hx,ax,o,k⟩ := Finish.detect r c sl n hn Y hy f
    refine ⟨X,u,hx,ax,o,?_⟩
    intro X' j hx' ax' oj g h gg hh tg th x loop
    exact k g h gg hh tg th _ (fill hx' hx ax' ax j oj g h x loop)

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
