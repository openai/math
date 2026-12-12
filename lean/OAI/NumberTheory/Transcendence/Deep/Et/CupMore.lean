module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cup
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodFlip
import OAI.NumberTheory.Transcendence.Geo.Topos.GodAction

/-!
# Units and graded commutativity

Companion to `Cup`.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Et

variable {A B C D E F R : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
  {X Y : Scheme.{0}} (p : A →+ B →+ C) {i j k : ℤ}

lemma cup_aug_left (a : A) (y : (cochain B X).E i) :
    (cup X p).f (zero_add i) (aug X a) y = (post X (p a)).f i y := by
  have h : (coeffCup X p).ActsLeft (U := Sh.const _ Unit) (coeffAug X a) (coeffPost X (p a)) :=
    fun _ _ _ _ => rfl
  exact h.onCochains y

lemma cup_aug_right (x : (cochain A X).E i) (b : B) :
    (cup X p).f (add_zero i) x (aug X b) = (post X (p.flip b)).f i x := by
  have h : (coeffCup X p).ActsRight (U := Sh.const _ Unit) (coeffAug X b)
      (coeffPost X (p.flip b)) :=
    fun _ _ _ _ => rfl
  exact h.onCochains x

lemma cupMul_dga [Ring R] : (cupMul X R).DGA (aug X 1) :=
  coeffCupMul_dga.rg

lemma cup_constClass_left (a : A) (y : cohom B X i) :
    (cup X p).H (zero_add i) (constClass X a) y = (post X (p a)).H i y := by
  obtain ⟨y,hy,rfl⟩ := Cx.cl_surj y
  rw [← cl_aug, Cx.Pairing.H_cl _ _ (cycle_aug _) hy, Cx.Hom.H_cl _ hy]
  exact congrArg _ (cup_aug_left p a y)

lemma cup_constClass_right (x : cohom A X i) (b : B) :
    (cup X p).H (add_zero i) x (constClass X b) = (post X (p.flip b)).H i x := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [← cl_aug, Cx.Pairing.H_cl _ _ hx (cycle_aug _), Cx.Hom.H_cl _ hx]
  exact congrArg _ (cup_aug_right p x b)

section
variable [CommRing R]

lemma one_cupH (x : cohom R X i) :
    cupH (zero_add i) (constClass X 1) x = x := by
  rw [cupH_apply, ← cl_aug, cupMul_dga.H_one_mul]

lemma cupH_one (x : cohom R X i) :
    cupH (add_zero i) x (constClass X 1) = x := by
  rw [cupH_apply, ← cl_aug, cupMul_dga.H_mul_one]

@[simp] lemma constClass_cupH (a : R) (x : cohom R X i) :
    cupH (zero_add i) (constClass X a) x = a • x := by
  rw [show constClass X a = a • constClass X 1 by simp [← constClass_smul],
    map_smul, LinearMap.smul_apply, one_cupH]

@[simp] lemma cupH_constClass (x : cohom R X i) (a : R) :
    cupH (add_zero i) x (constClass X a) = a • x := by
  rw [show constClass X a = a • constClass X 1 by simp [← constClass_smul],
    map_smul, cupH_one]

end

/-! ## Flip -/

namespace CupFlipAux

open Cx Pairing
variable {I J K I' J' K' : Cx}
  {r s t : Pairing I J K} {r' s' t' : Pairing I' J' K'}

def changeSrc (u : Pairing.Homotopy s t) (e : r = s) : Pairing.Homotopy r t where
  s := u.s
  d_s _ hi hj hk _ _ := by rw [e, u.d_s _ hi hj hk]

lemma maps {u : Pairing.Homotopy s t} {v : Pairing.Homotopy s' t'} {e : r = s} {e' : r' = s'}
    {a b c} (h : u.Maps v a b c) :
    (changeSrc u e).Maps (changeSrc v e') a b c := h

end CupFlipAux

section

variable (q : B →+ A →+ C) (hp : ∀ a b, p a b = q b a)

variable (X)
include hp

def cupFlip : Cx.Pairing.Homotopy (cup X p) (cup X q).flip :=
  CupFlipAux.changeSrc ((coeffCup X q).flipHomotopy (Sh.const _ Unit))
    (by rw [coeffCup_flip, show p = q.flip by ext; apply hp])

lemma cupFlip_post (r : D →+ E →+ F) (s : E →+ D →+ F) (hr : ∀ d e, r d e = s e d)
    (f : A →+ D) (g : B →+ E) (t : C →+ F)
    (ht : ∀ a b, t (p a b) = r (f a) (g b)) :
    (cupFlip X p q hp).Maps (cupFlip X r s hr) (post X f) (post X g) (post X t) := by
  unfold cupFlip
  apply CupFlipAux.maps
  exact (coeffCup_post (X := X) q s g f t (fun b a => by rw [← hp, ht, hr])).flipHomotopy
    (Sh.const _ Unit)

variable {X}

lemma cupFlip_pull (f : Y ⟶ X) :
    (cupFlip X p q hp).Maps (cupFlip Y p q hp) (pull A f) (pull B f) (pull C f) := by
  unfold cupFlip
  apply CupFlipAux.maps
  exact (coeffCup_pull q f).flipHomotopy_rg

lemma cup_comm (h : i+j=k) (x : cohom A X i) (y : cohom B X j) :
    (cup X p).H h x y = Cx.sign (i*j) • (cup X q).H (by omega) y x := by
  rw [(cupFlip X p q hp).H_eq, Cx.Pairing.flip_H_apply]

end

lemma cupH_comm [CommRing R] (h : i+j=k) (x : cohom R X i) (y : cohom R X j) :
    cupH h x y = Cx.sign (i*j) • cupH (by omega) y x := by
  rw [cupH_apply, cupH_apply]
  exact cup_comm (A := R) (X := X) AddMonoidHom.mul AddMonoidHom.mul mul_comm h x y

variable {I : Type*} [Category* I]

def viaCupFlip (K : I ⥤ Scheme.{0}) (p : A →+ B →+ C) (q : B →+ A →+ C)
    (hp : ∀ a b, p a b = q b a) :
    Cx.PairingF.Homotopy (viaCup K p) (viaCup K q).flip where
  app _ := cupFlip _ p q hp
  naturality f := cupFlip_pull p q hp (K.map f.unop)

variable [CartesianMonoidalCategory I] (K : I ⥤ Scheme.{0})

lemma cross_commUpTo [CommRing R] [BraidedCategory I] :
    (cross K R).CommUpTo :=
  Cx.PairingF.cross_commUpTo _
    (viaCupFlip K (AddMonoidHom.mul : R →+ R →+ R) AddMonoidHom.mul mul_comm)

lemma cross_isUnit [Ring R] : (cross K R).IsUnit (aug _ 1) :=
  (viaCup K (AddMonoidHom.mul : R →+ R →+ R)).cross_isUnit_of_dga
    (fun _ => aug _ 1) (fun _ => cupMul_dga) (fun _ => pull_aug ..)

end Et

namespace Cell

open MonoidalCategory
open BraidedCategory

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
  (F : C ⥤ Scheme.{0}) (R : Type*) [CommRing R]
  {X Y Z : Cell C} {i j k : ℤ}

private lemma oneEX_eq : oneEX F R =
    ((single (𝟙_ C)).coh (Et.via F R)).cl
      ((cohSingleIso (Et.via F R) (𝟙_ C)).inv.f 0 (Et.aug _ 1)) := by
  rw [oneEX, ← Et.cl_aug]
  exact (cohSingleIso (Et.via F R) (𝟙_ C)).inv.H_cl (Et.cross_isUnit F).cycle

lemma crossEX_one_left (x : X.HEX F R i) :
    crossEX F R (zero_add i) (oneEX F R) x = pullEX F R i (λ_ X).hom x := by
  rw [oneEX_eq]
  exact (Et.cross_isUnit (R := R) F).cell.leftH X x

lemma crossEX_one_right (x : X.HEX F R i) :
    crossEX F R (add_zero i) x (oneEX F R) = pullEX F R i (ρ_ X).hom x := by
  rw [oneEX_eq]
  exact (Et.cross_isUnit (R := R) F).cell.rightH X x

lemma crossEX_comm [BraidedCategory C] (h : i+j=k)
    (x : X.HEX F R i) (y : Y.HEX F R j) :
    crossEX F R h x y =
      Cx.sign (i*j) • pullEX F R k (β_ X Y).hom
        (crossEX F R (by omega) y x) :=
  (Et.cross_commUpTo (R := R) F).cell.H X Y h x y

@[simp] lemma singleEX_oneEX :
    singleEX F R 0 (𝟙_ C) (oneEX F R) = Et.constClass _ 1 :=
  LinearEquiv.apply_symm_apply _ _

@[simp] lemma natEX_oneEX {G : C ⥤ Scheme.{0}} (τ : F ⟶ G) :
    (𝟙_ (Cell C)).natEX R 0 τ (oneEX G R) = oneEX F R := by
  apply (singleEX F R 0 (𝟙_ C)).injective
  refine (singleEX_natEX (A := 𝟙_ C) F R τ (oneEX G R)).trans ?_
  rw [singleEX_oneEX, singleEX_oneEX, Et.pullH_constClass]

@[simp] lemma postEX_oneEX {S : Type*} [CommRing S] (σ : R →+* S) :
    (𝟙_ (Cell C)).postEX F 0 σ.toAddMonoidHom (oneEX F R) = oneEX F S := by
  apply (singleEX F S 0 (𝟙_ C)).injective
  refine (singleEX_postEX (A := 𝟙_ C) F R σ.toAddMonoidHom (oneEX F R)).trans ?_
  rw [singleEX_oneEX, singleEX_oneEX, Et.post_constClass]
  simp

end Cell

/-! ## Adic products -/

open Deep
attribute [local instance] Cell.addCommGroupForEtTower

namespace Et

variable {X Y : Scheme.{0}} (p : ℕ) [Fact p.Prime] {i j k : ℤ}

lemma cupTower_comm (h : i+j=k) :
    (cupTower (X := X) p (show j+i=k by omega)).flip.Maps (cupTower p h)
      (.id _) (.id _) (Cx.sign (i*j) • ATower.Hom.id _) := by
  intro n x y
  rw [ATower.Hom.zsmul_f, AddMonoidHom.zsmul_apply]
  exact (cupH_comm (R := ZMod (p^n)) h x y).symm

def oneZ (X : Scheme.{0}) (p : ℕ) [Fact p.Prime] : cohomZ X p 0 :=
  (constTower X p).lim (ATower.baseLift p 1)

def oneQ (X : Scheme.{0}) (p : ℕ) [Fact p.Prime] : cohomQ X p 0 :=
  (tower X p 0).toRat (oneZ X p)

@[simp] lemma oneZ_apply (n : ℕ) :
    oneZ X p n = constClass X (1 : ZMod (p^n)) := by simp [oneZ]

@[simp] lemma pullTower_oneZ (f : X ⟶ Y) :
    (pullTower p 0 f).lim (oneZ Y p) = oneZ X p := by ext; simp

@[simp] lemma pullTower_oneQ (f : X ⟶ Y) :
    (pullTower p 0 f).rat (oneQ Y p) = oneQ X p := by simp [oneQ]

@[simp] lemma cupTower_one_left :
    (cupTower p (zero_add i)).applyHom (oneZ X p) = ATower.Hom.id _ := by ext; simp

@[simp] lemma cupTower_one_right :
    (cupTower p (add_zero i)).flip.applyHom (oneZ X p) = ATower.Hom.id _ := by
  ext
  rw [ATower.BiHom.applyHom_f, ATower.BiHom.flip_f]; simp

@[simp] lemma oneZ_cupTower (x : cohomZ X p i) :
    (cupTower p (zero_add i)).lim (oneZ X p) x = x := by ext; simp

@[simp] lemma cupTower_oneZ (x : cohomZ X p i) :
    (cupTower p (add_zero i)).lim x (oneZ X p) = x := by ext; simp

@[simp] lemma oneQ_cupTower (x : cohomQ X p i) :
    (cupTower p (zero_add i)).rat (oneQ X p) x = x := by
  rw [oneQ, ← ATower.BiHom.applyHom_rat, cupTower_one_left]; simp

@[simp] lemma cupTower_oneQ (x : cohomQ X p i) :
    (cupTower p (add_zero i)).rat x (oneQ X p) = x := by
  rw [oneQ, ← LinearMap.flip_apply, ← ATower.BiHom.flip_rat,
    ← ATower.BiHom.applyHom_rat, cupTower_one_right]; simp

end Et

namespace Cell
open MonoidalCategory BraidedCategory

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
  (F : C ⥤ Scheme.{0})
  (p : ℕ) [Fact p.Prime]
  {X Y : Cell C} {i j k : ℤ}

lemma crossEtTowerX_comm [BraidedCategory C] (h : i+j=k) :
    (crossEtTowerX F p (show j+i=k by omega)).flip.Maps (crossEtTowerX F p h)
      (.id _) (.id _) (Cx.sign (i*j) • pullEtTowerX F p k (β_ X Y).hom) := by
  intro n x y
  rw [ATower.Hom.zsmul_f, AddMonoidHom.zsmul_apply]
  exact (crossEX_comm F (ZMod (p^n)) h x y).symm

def oneETZX : (𝟙_ (Cell C)).ETZX F p 0 where
  val n := oneEX F (ZMod (p^n))
  compat h := postEX_oneEX F _ (ZMod.castHom (pow_dvd_pow p h) _)

@[simp] lemma oneETZX_apply (n : ℕ) :
    oneETZX F p n = oneEX F (ZMod (p^n)) := rfl

def oneETX : (𝟙_ (Cell C)).ETX F p 0 :=
  ATower.toRat _ (oneETZX F p)

@[simp] lemma singleEtTowerX_oneETZX :
    (singleEtTowerX F p 0 (𝟙_ C)).lim (oneETZX F p) = Et.oneZ _ p := by
  ext; simp

@[simp] lemma singleEtTowerX_oneETX :
    (singleEtTowerX F p 0 (𝟙_ C)).rat (oneETX F p) = Et.oneQ _ p := by
  unfold oneETX Et.oneQ
  rw [← singleEtTowerX_oneETZX]
  exact ATower.Hom.rat_toRat _ _

@[simp] lemma crossEtTowerX_one_left :
    (crossEtTowerX F p (zero_add i)).applyHom (oneETZX F p) =
      pullEtTowerX F p i (λ_ X).hom := by
  ext n x
  exact crossEX_one_left F (ZMod (p^n)) x

@[simp] lemma crossEtTowerX_one_right :
    (crossEtTowerX F p (add_zero i)).flip.applyHom (oneETZX F p) =
      pullEtTowerX F p i (ρ_ X).hom := by
  ext n x
  exact crossEX_one_right F (ZMod (p^n)) x

@[simp] lemma natEtTowerX_oneETZX {G : C ⥤ Scheme.{0}} (τ : F ⟶ G) :
    ((𝟙_ (Cell C)).natEtTowerX p 0 τ).lim (oneETZX G p) = oneETZX F p := by ext; simp

@[simp] lemma natEtTowerX_oneETX {G : C ⥤ Scheme.{0}} (τ : F ⟶ G) :
    ((𝟙_ (Cell C)).natEtTowerX p 0 τ).rat (oneETX G p) = oneETX F p := by simp [oneETX]

lemma oneETZX_cross (x : X.ETZX F p i) :
    (crossEtTowerX F p (zero_add i)).lim (oneETZX F p) x =
      (pullEtTowerX F p i (λ_ X).hom).lim x := by
  rw [← ATower.BiHom.applyHom_lim, crossEtTowerX_one_left]

lemma cross_oneETZX (x : X.ETZX F p i) :
    (crossEtTowerX F p (add_zero i)).lim x (oneETZX F p) =
      (pullEtTowerX F p i (ρ_ X).hom).lim x := by
  rw [← LinearMap.flip_apply, ← ATower.BiHom.flip_lim,
    ← ATower.BiHom.applyHom_lim, crossEtTowerX_one_right]

lemma oneETX_cross (x : X.ETX F p i) :
    (crossEtTowerX F p (zero_add i)).rat (oneETX F p) x =
      (pullEtTowerX F p i (λ_ X).hom).rat x := by
  rw [oneETX, ← ATower.BiHom.applyHom_rat, crossEtTowerX_one_left]

lemma cross_oneETX (x : X.ETX F p i) :
    (crossEtTowerX F p (add_zero i)).rat x (oneETX F p) =
      (pullEtTowerX F p i (ρ_ X).hom).rat x := by
  rw [oneETX, ← LinearMap.flip_apply, ← ATower.BiHom.flip_rat,
    ← ATower.BiHom.applyHom_rat, crossEtTowerX_one_right]

end Cell
end OAI.NumberTheory.Transcendence
