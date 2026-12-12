module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing
public import OAI.NumberTheory.Transcendence.Deep.Et.AdicOps
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CartesianCross
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CrossCone
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.SFT
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbPairing

/-! # Étale cup products

Constant coefficients. API follows `Geo.Betti.Cup`.

* `Et.cup X p` for additive pairing `p : A →+ B →+ C`;
  `Et.cupMul X R` for ring multiplication; on cohomology
  `Et.cupH` in bilinear form (commutative ring).
* `Et.viaCup`: cup product of diagrams.
* `Et.cross` external product (ring case).
* `Cell.crossEX` (`crossHet`), `Cell.crossEtTowerX`
  (`crossETZX`, `crossETX`, `crossETZ`, `crossET`), and
  `Et.cupTower` (`cupZ`, `cupQ`).

If instance inference fails on the levels of a tower, try
`attribute [local instance] Cell.addCommGroupForEtTower`.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Et

variable {A B C D E F R S T : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
  [Ring T]
  {X Y : Scheme.{0}} (p : A →+ B →+ C) {i j k : ℤ}

abbrev coeffCup (X : Scheme.{0}) (p : A →+ B →+ C) :
    CxSh.Pairing (coeff A X) (coeff B X) (coeff C X) :=
  .const _ (Cx.single.pairing (zero_add 0) p)

lemma coeffCup_pull (f : X ⟶ Y) :
    (coeffCup Y p).MapsArrow (coeffCup X p)
      (.const (EtSite.map f) (.id _))
      (.const (EtSite.map f) (.id _))
      (.const (EtSite.map f) (.id _)) :=
  ⟨rfl, rfl, fun _ _ _ _ _ _ _ => rfl⟩

lemma coeffCup_post (q : D →+ E →+ F) (f : A →+ D) (g : B →+ E) (t : C →+ F)
    (h : ∀ a b, t (p a b) = q (f a) (g b)) :
    (coeffCup X p).Maps (coeffCup X q) (coeffPost X f) (coeffPost X g) (coeffPost X t) :=
  fun _ _ _ _ _ _ _ => Cx.single.ext (h _ _)

lemma coeffCup_assoc (q : C →+ D →+ E) (r : B →+ D →+ F) (t : A →+ F →+ E)
    (h : ∀ a b d, q (p a b) d = t a (r b d)) :
    (coeffCup X p).Assoc (coeffCup X q) (coeffCup X r) (coeffCup X t) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Cx.single.ext (h _ _ _)

lemma coeffCup_leftLinear [Module T A] [Module T C]
    (h : ∀ (r : T) a b, p (r • a) b = r • p a b) :
    (coeffCup X p).LeftLinear T :=
  fun _ _ _ _ _ r _ _ => Cx.single.ext (h r _ _)

lemma coeffCup_rightLinear [Module T B] [Module T C]
    (h : ∀ (r : T) a b, p a (r • b) = r • p a b) :
    (coeffCup X p).RightLinear T :=
  fun _ _ _ _ _ r _ _ => Cx.single.ext (h r _ _)

lemma coeffCup_flip : (coeffCup X p).flip = coeffCup X p.flip := by
  refine CxSh.Pairing.ext fun x => ?_
  exact (congrArg (fun P => CxSh.Pairing.app P x)
    (AbSh.Pairing.flip_singleZero (.const (EtSite X) p)) :)

abbrev coeffCupMul (X : Scheme.{0}) (R : Type*) [Ring R] :=
  coeffCup X (AddMonoidHom.mul : R →+ R →+ R)

def coeffAug (X : Scheme.{0}) : A →+ (coeff A X).globalCx.E 0 :=
  ((coeffConst X A).f 0).comp (Cx.single.mk 0)

@[simp] lemma intoRsections_coeffAug (a : A) :
    (coeff A X).intoRsections.f 0 (coeffAug X a) = aug X a := rfl

lemma coeffCupMul_dga [Ring R] : (coeffCupMul X R).DGA (coeffAug X 1) :=
  fun _ => Cx.single.mul_dga

lemma coeffCupMul_flip [CommRing R] : (coeffCupMul X R).flip = coeffCupMul X R :=
  CxSh.Pairing.ext fun _ => Cx.single.flip_mul

lemma coeffCupMul_bilinear [CommRing R] : (coeffCupMul X R).Bilinear R :=
  fun _ => Cx.single.bilinear_mul

/-! ## Cup product -/

abbrev cup (X : Scheme.{0}) (p : A →+ B →+ C) :
    Cx.Pairing (cochain A X) (cochain B X) (cochain C X) :=
  (coeffCup X p).rg

lemma cup_pull (f : X ⟶ Y) :
    (cup Y p).Maps (cup X p) (pull A f) (pull B f) (pull C f) :=
  (coeffCup_pull p f).rg

lemma cup_post (q : D →+ E →+ F) (f : A →+ D) (g : B →+ E) (t : C →+ F)
    (h : ∀ a b, t (p a b) = q (f a) (g b)) :
    (cup X p).Maps (cup X q) (post X f) (post X g) (post X t) :=
  (coeffCup_post p q f g t h).rg

lemma cup_assoc (q : C →+ D →+ E) (r : B →+ D →+ F) (t : A →+ F →+ E)
    (h : ∀ a b d, q (p a b) d = t a (r b d)) :
    (cup X p).Assoc (cup X q) (cup X r) (cup X t) :=
  (coeffCup_assoc p q r t h).rg

lemma cup_leftLinear [Module T A] [Module T C]
    (h : ∀ (r : T) a b, p (r • a) b = r • p a b) :
    (cup X p).LeftLinear T :=
  (coeffCup_leftLinear p h).rg

lemma cup_rightLinear [Module T B] [Module T C]
    (h : ∀ (r : T) a b, p a (r • b) = r • p a b) :
    (cup X p).RightLinear T :=
  (coeffCup_rightLinear p h).rg

lemma cup_augMap :
    (Cx.single.pairing (zero_add 0) p).Maps (cup X p)
      (augMap X A) (augMap X B) (augMap X C) :=
  (coeffCup X p).maps_intoRsections.comp (fun _ _ _ _ _ _ => rfl)

@[simp] lemma cup_aug_aug (a : A) (b : B) :
    (cup X p).f (zero_add 0) (aug X a) (aug X b) = aug X (p a b) :=
  (cup_augMap p (zero_add 0) (Cx.single.mk 0 a) (Cx.single.mk 0 b)).symm

abbrev cupMul (X : Scheme.{0}) (R : Type*) [Ring R] :=
  cup X (AddMonoidHom.mul : R →+ R →+ R)

lemma cupMul_assoc [Ring R] :
    (cupMul X R).Assoc (cupMul X R) (cupMul X R) (cupMul X R) :=
  coeffCupMul_dga.assoc.rg

lemma cupMul_post [Ring R] [Ring S] (f : R →+* S) :
    (cupMul X R).Maps (cupMul X S) (post X f.toAddMonoidHom)
      (post X f.toAddMonoidHom) (post X f.toAddMonoidHom) :=
  cup_post _ _ _ _ _ (map_mul f)

lemma cupMul_bilinear [CommRing R] : (cupMul X R).Bilinear R :=
  coeffCupMul_bilinear.rg

/-! ## Product on cohomology -/

section
variable [CommRing R] [CommRing S] {ij jk l : ℤ}

/-- Cup product, in linear-map form. -/
def cupH (h : i+j=k) : cohom R X i →ₗ[R] cohom R X j →ₗ[R] cohom R X k :=
  (cupMul X R).HLinear cupMul_bilinear h

lemma cupH_apply (h : i+j=k) (x : cohom R X i) (y : cohom R X j) :
    cupH h x y = (cupMul X R).H h x y := rfl

@[simp] lemma cupH_cl (h : i+j=k) {x : (cochain R X).E i} {y : (cochain R X).E j}
    (hx : (cochain R X).Cycle x) (hy : (cochain R X).Cycle y) :
    cupH h ((cochain R X).cl x) ((cochain R X).cl y) =
      (cochain R X).cl ((cupMul X R).f h x y) :=
  (cupMul X R).H_cl h hx hy

lemma cupH_assoc (h : i+j=ij) (g : j+k=jk) (e : ij+k=l)
    (x : cohom R X i) (y : cohom R X j) (z : cohom R X k) :
    cupH e (cupH h x y) z = cupH (by omega) x (cupH g y z) :=
  cupMul_assoc.H h g e x y z

@[simp] lemma pullH_cupH (f : X ⟶ Y) (h : i+j=k) (x : cohom R Y i) (y : cohom R Y j) :
    pullH R f k (cupH h x y) = cupH h (pullH R f i x) (pullH R f j y) := by
  exact (cup_pull (AddMonoidHom.mul : R →+ R →+ R) f).H h x y

lemma post_cupH (f : R →+* S) (h : i+j=k) (x : cohom R X i) (y : cohom R X j) :
    (post X f.toAddMonoidHom).H k (cupH h x y) =
      cupH h ((post X f.toAddMonoidHom).H i x) ((post X f.toAddMonoidHom).H j y) :=
  (cupMul_post f).H h x y

end

/-! ## Diagram cup products -/

variable {I : Type*} [Category* I]

/-- Cup product on a diagram of schemes. -/
def viaCup (K : I ⥤ Scheme.{0}) (p : A →+ B →+ C) :
    Cx.PairingF (via K A) (via K B) (via K C) where
  app i := cup (K.obj i.unop) p
  naturality _ := cup_pull ..

variable (K : I ⥤ Scheme.{0})

@[simp] lemma viaCup_app (e : Iᵒᵖ) : (viaCup K p).app e = cup (K.obj e.unop) p := rfl

lemma viaCup_post (q : D →+ E →+ F) (f : A →+ D) (g : B →+ E) (t : C →+ F)
    (hp : ∀ a b, t (p a b) = q (f a) (g b)) :
    (viaCup K p).Maps (viaCup K q) (viaPost K f) (viaPost K g) (viaPost K t) :=
  fun _ => cup_post p q f g t hp

lemma viaCup_bilinear [CommRing R] :
    (viaCup K (AddMonoidHom.mul : R →+ R →+ R)).Bilinear R :=
  fun _ => cupMul_bilinear

variable {K}

lemma viaCup_pull {L : I ⥤ Scheme.{0}} (f : K ⟶ L) :
    (viaCup L p).Maps (viaCup K p) (viaPull A f) (viaPull B f) (viaPull C f) :=
  fun e => cup_pull p (f.app e.unop)

/-! ## External products -/

open CartesianMonoidalCategory

variable [CartesianMonoidalCategory I] (K)

abbrev cross (R : Type*) [Ring R] : Cx.Cross.MonCross (via K R) :=
  (viaCup K AddMonoidHom.mul).cross

variable [Ring R]

lemma cross_app (X Y : I) :
    (cross K R).app X Y =
      (cupMul _ R).pre (pull R (K.map (fst X Y))) (pull R (K.map (snd X Y))) := rfl

lemma cross_isAssoc : (cross K R).IsAssoc :=
  Cx.PairingF.cross_isAssoc _ fun _ => cupMul_assoc

lemma cross_post [Ring S] (f : R →+* S) :
    (cross K R).Maps (cross K S) (viaPost K f.toAddMonoidHom)
      (viaPost K f.toAddMonoidHom) (viaPost K f.toAddMonoidHom) :=
  (viaCup_post (AddMonoidHom.mul : R →+ R →+ R) K _ _ _ _ (map_mul f)).cross

lemma cross_bilinear {R : Type*} [CommRing R] : (cross K R).Bilinear R :=
  (viaCup_bilinear K).cross

variable {K}

lemma cross_pull {L : I ⥤ Scheme.{0}} (φ : K ⟶ L) :
    (cross L R).Maps (cross K R) (viaPull R φ) (viaPull R φ) (viaPull R φ) :=
  (viaCup_pull (AddMonoidHom.mul : R →+ R →+ R) φ).cross

end OAI.NumberTheory.Transcendence.Et

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.Cell

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
  (F : C ⥤ Scheme.{0}) (R : Type*) [CommRing R]
  {X Y Z : Cell C} {i j k : ℤ}

def crossEX (h : i+j=k) :
    X.HEX F R i →ₗ[R] Y.HEX F R j →ₗ[R] (X ⊗ Y).HEX F R k :=
  ((Et.cross F R).cell X Y).HLinear (Et.cross_bilinear F).cell h

lemma crossEX_apply (h : i+j=k) (x : X.HEX F R i) (y : Y.HEX F R j) :
    crossEX F R h x y = ((Et.cross F R).cell X Y).H h x y := rfl

lemma pullEX_crossEX {X' Y' : Cell C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : i+j=k) (x : X'.HEX F R i) (y : Y'.HEX F R j) :
    pullEX F R k (f ⊗ₘ g) (crossEX F R h x y) =
      crossEX F R h (pullEX F R i f x) (pullEX F R j g y) :=
  ((Et.cross F R).cell_naturality f g).H h x y

lemma postEX_crossEX {S : Type*} [CommRing S] (f : R →+* S)
    (h : i+j=k) (x : X.HEX F R i) (y : Y.HEX F R j) :
    (X ⊗ Y).postEX F k f.toAddMonoidHom (crossEX F R h x y) =
      crossEX F S h (X.postEX F i f.toAddMonoidHom x) (Y.postEX F j f.toAddMonoidHom y) :=
  (Et.cross_post F f).cell.H h x y

lemma coeffEX_crossEX {S : Type*} [CommRing S] (f : R →+* S)
    (h : i+j=k) (x : X.HEX F R i) (y : Y.HEX F R j) :
    (X ⊗ Y).coeffEX F k f (crossEX F R h x y) =
      crossEX F S h (X.coeffEX F i f x) (Y.coeffEX F j f y) :=
  postEX_crossEX F R f h x y

lemma natEX_crossEX {G : C ⥤ Scheme.{0}} (τ : F ⟶ G)
    (h : i+j=k) (x : X.HEX G R i) (y : Y.HEX G R j) :
    (X ⊗ Y).natEX R k τ (crossEX G R h x y) =
      crossEX F R h (X.natEX R i τ x) (Y.natEX R j τ y) :=
  (Et.cross_pull τ).cell.H h x y

lemma crossEX_assoc {a b c : ℤ} (ha : i+j=a) (hb : j+k=b) (hc : a+k=c)
    (x : X.HEX F R i) (y : Y.HEX F R j) (z : Z.HEX F R k) :
    crossEX F R hc (crossEX F R ha x y) z =
      pullEX F R c (α_ X Y Z).hom (crossEX F R (by omega) x (crossEX F R hb y z)) := by
  have h := ((Et.cross_isAssoc (R := R) F).cell X Y Z).H ha hb hc x y z
  exact h.trans (Cx.Pairing.post_H_apply _ _ _ _ _)

lemma singleEX_crossEX {A B : C} (h : i+j=k)
    (x : (single A).HEX F R i) (y : (single B).HEX F R j) :
    singleEX F R k (A ⊗ B)
      (pullEX F R k (tensorSingleIso (MonoidalCategory.tensor C) A B).inv
        (crossEX F R h x y)) =
      Et.cupH h
        (Et.pullH R (F.map (CartesianMonoidalCategory.fst A B)) i (singleEX F R i A x))
        (Et.pullH R (F.map (CartesianMonoidalCategory.snd A B)) j (singleEX F R j B y)) := by
  have e := ((Et.cross F R).cell_single A B).H h x y
  rw [Cx.Hom.comp_H, Et.cross_app, Cx.Pairing.pre_H_apply] at e
  exact e

def oneEX : (𝟙_ (Cell C)).HEX F R 0 :=
  (singleEX F R 0 (𝟙_ C)).symm (Et.constClass _ 1)

variable {s t i' j' k' : ℤ} (h : i+j=k)

lemma shiftEX_crossEX (a : s+i'=i) (b : t+j'=j) (d : (s+t)+k'=k)
    (x : (X.shift s).HEX F R i) (y : (Y.shift t).HEX F R j) :
    (X ⊗ Y).shiftEX F R d
      (pullEX F R k (tensorShift (MonoidalCategory.tensor C) X Y s t).inv
        (crossEX F R h x y)) =
      Cx.sign (t*i') • crossEX F R (k := k') (by omega) (X.shiftEX F R a x) (Y.shiftEX F R b y) :=
  (Et.cross F R).H_cell_shift h a b d x y

lemma shiftEX_crossEX_left (a : s+i'=i) (d : s+k'=k)
    (x : (X.shift s).HEX F R i) (y : Y.HEX F R j) :
    (X ⊗ Y).shiftEX F R d
      (pullEX F R k (tensorShiftLeft (MonoidalCategory.tensor C) X Y s).inv
        (crossEX F R h x y)) =
      crossEX F R (by omega) (X.shiftEX F R a x) y :=
  (Et.cross F R).H_cell_shiftLeft h a d x y

lemma shiftEX_crossEX_right (b : t+j'=j) (d : t+k'=k)
    (x : X.HEX F R i) (y : (Y.shift t).HEX F R j) :
    (X ⊗ Y).shiftEX F R d
      (pullEX F R k (tensorShiftRight (MonoidalCategory.tensor C) X Y t).inv
        (crossEX F R h x y)) =
      Cx.sign (t*i) • crossEX F R (k := k') (by omega) x (Y.shiftEX F R b y) :=
  (Et.cross F R).H_cell_shiftRight h b d x y

variable {S : Scheme.{0}}

abbrev crossHet {X Y : Cell (SFT S)} (R : Type*) [CommRing R] (h : i+j=k) :
    X.Het R i →ₗ[R] Y.Het R j →ₗ[R] (X ⊗ Y).Het R k :=
  crossEX (SFT.forget S) R h

end OAI.NumberTheory.Transcendence.Cell

/-! ## Adic products

Morphisms on towers (`ATower.BiHom`); `.lim` on classical inverse
limit cohomology; `.rat` after extension of scalars. `BiHom.Maps` etc
are at tower level; use `.lim` and `.rat` on these too.

`crossETZ` etc are abbreviations; simp unfolds into `.lim` and `.rat`.
-/

namespace OAI.NumberTheory.Transcendence

open Deep
section
variable {p : ℕ} [Fact p.Prime]

namespace Deep.ATower.BiHom

variable {A B C AB BC L R : ATower p}

def AssocAlong (f : A.BiHom B AB) (g : AB.BiHom C L)
    (f' : B.BiHom C BC) (g' : A.BiHom BC R) (t : R.Hom L) : Prop :=
  ∀ (n : ℕ) (x : A n) (y : B n) (z : C n),
    g.f n (f.f n x y) z = t.f n (g'.f n x (f'.f n y z))

variable {f : A.BiHom B AB} {g : AB.BiHom C L}
  {f' : B.BiHom C BC} {g' : A.BiHom BC R} {t : R.Hom L}

lemma AssocAlong.lim (h : f.AssocAlong g f' g' t) (x y z) :
    g.lim (f.lim x y) z = t.lim (g'.lim x (f'.lim y z)) :=
  Lim.ext fun n => h n (x n) (y n) (z n)

lemma AssocAlong.rat (h : f.AssocAlong g f' g' t) (x y z) :
    g.rat (f.rat x y) z = t.rat (g'.rat x (f'.rat y z)) := by
  rcases A.exists_tmul x with ⟨_,_,rfl⟩
  rcases B.exists_tmul y with ⟨_,_,rfl⟩
  rcases C.exists_tmul z with ⟨_,_,rfl⟩
  simp [h.lim, mul_assoc]

end Deep.ATower.BiHom

namespace Et

section
variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module R N] [Module R P]

def toBiAdd (a : M →ₗ[R] N →ₗ[R] P) : M →+ N →+ P where
  toFun x := (a x).toAddMonoidHom
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl

@[simp] lemma toBiAdd_apply (a : M →ₗ[R] N →ₗ[R] P) (x y) :
    toBiAdd a x y = a x y := rfl

end

variable {X Y : Scheme.{0}} {i j k : ℤ} (p)

def cupTower (h : i+j=k) : (tower X p i).BiHom (tower X p j) (tower X p k) where
  f n := (cupMul X (ZMod (p^n))).H h
  comm hn := post_cupH (ZMod.castHom (pow_dvd_pow p hn) _) h

@[simp] lemma cupTower_f (h : i+j=k) (n : ℕ) :
    (cupTower (X := X) p h).f n = toBiAdd (cupH (R := ZMod (p^n)) h) := rfl

@[simp] abbrev cupZ (h : i+j=k) :
    cohomZ X p i →ₗ[ℤ_[p]] cohomZ X p j →ₗ[ℤ_[p]] cohomZ X p k :=
  (cupTower p h).lim

@[simp] abbrev cupQ (h : i+j=k) :
    cohomQ X p i →ₗ[ℚ_[p]] cohomQ X p j →ₗ[ℚ_[p]] cohomQ X p k :=
  (cupTower p h).rat

lemma pullTower_cupTower (f : X ⟶ Y) (h : i+j=k) :
    (cupTower p h).Maps (cupTower p h)
      (pullTower p i f) (pullTower p j f) (pullTower p k f) :=
  fun _ => pullH_cupH f h

lemma cupTower_assoc {ij jk l : ℤ} (h : i+j=ij) (g : j+k=jk) (e : ij+k=l) :
    (cupTower (X := X) p h).AssocAlong (cupTower p e) (cupTower p g)
      (cupTower p (by omega)) (.id _) :=
  fun _ => cupH_assoc h g e

lemma cupTower_constTower :
    (ATower.baseMul p).Maps (cupTower p (zero_add 0))
      (constTower X p) (constTower X p) (constTower X p) := by
  intro n x y
  simp only [cupTower_f, toBiAdd_apply, constTower_f]
  simp only [← cl_aug]
  rw [cupH_cl (R := ZMod (p^n)) _ (cycle_aug x) (cycle_aug y)]
  exact congrArg _ (cup_aug_aug (A := ZMod (p^n)) (X := X) AddMonoidHom.mul x y).symm

end Et
end

namespace Cell

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
  (F : C ⥤ Scheme.{0})
  {X Y Z : Cell C} {i j k : ℤ}

variable (p : ℕ) [Fact p.Prime]

def crossEtTowerX (h : i+j=k) :
    (X.etTowerX F p i).BiHom (Y.etTowerX F p j) ((X ⊗ Y).etTowerX F p k) where
  f n := ((Et.cross F (ZMod (p^n))).cell X Y).H h
  comm hn := postEX_crossEX F _ (ZMod.castHom (pow_dvd_pow p hn) _) h

@[simp] lemma crossEtTowerX_f (h : i+j=k) (n : ℕ) :
    (crossEtTowerX (X := X) (Y := Y) F p h).f n =
      Et.toBiAdd (crossEX F (ZMod (p^n)) h) := rfl

@[simp] abbrev crossETZX (h : i+j=k) :
    X.ETZX F p i →ₗ[ℤ_[p]] Y.ETZX F p j →ₗ[ℤ_[p]] (X ⊗ Y).ETZX F p k :=
  (crossEtTowerX F p h).lim

@[simp] abbrev crossETX (h : i+j=k) :
    X.ETX F p i →ₗ[ℚ_[p]] Y.ETX F p j →ₗ[ℚ_[p]] (X ⊗ Y).ETX F p k :=
  (crossEtTowerX F p h).rat

lemma pullEtTowerX_crossEtTowerX {X' Y' : Cell C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : i+j=k) :
    (crossEtTowerX F p h).Maps (crossEtTowerX F p h)
      (pullEtTowerX F p i f) (pullEtTowerX F p j g) (pullEtTowerX F p k (f ⊗ₘ g)) :=
  fun _ => pullEX_crossEX F _ f g h

lemma natEtTowerX_crossEtTowerX {G : C ⥤ Scheme.{0}}
    (τ : F ⟶ G) (h : i+j=k) :
    (crossEtTowerX G p h).Maps (crossEtTowerX F p h)
      (X.natEtTowerX p i τ) (Y.natEtTowerX p j τ) ((X ⊗ Y).natEtTowerX p k τ) :=
  fun _ => natEX_crossEX F _ τ h

lemma crossEtTowerX_assoc {a b c : ℤ} (ha : i+j=a) (hb : j+k=b) (hc : a+k=c) :
    (crossEtTowerX F p ha).AssocAlong (crossEtTowerX F p hc)
      (crossEtTowerX F p hb) (crossEtTowerX F p (by omega))
      (pullEtTowerX F p c (α_ X Y Z).hom) :=
  fun _ => crossEX_assoc F _ ha hb hc

lemma singleEtTowerX_crossEtTowerX (A B : C) (h : i+j=k) :
    (crossEtTowerX F p h).Maps (Et.cupTower p h)
      ((Et.pullTower p i (F.map (CartesianMonoidalCategory.fst A B))).comp
        (singleEtTowerX F p i A))
      ((Et.pullTower p j (F.map (CartesianMonoidalCategory.snd A B))).comp
        (singleEtTowerX F p j B))
      ((singleEtTowerX F p k (A ⊗ B)).comp
        (pullEtTowerX F p k (tensorSingleIso (MonoidalCategory.tensor C) A B).inv)) :=
  fun _ => singleEX_crossEX F _ h

variable {s t i' j' k' : ℤ} (h : i+j=k)

/-- Workaround for a typeclass inference issue with `(etTowerX ..).X n`. -/
local instance addCommGroupForEtTower (K : Cx) (i : ℤ) : AddCommGroup (K.H i) := inferInstance

lemma shiftEtTowerX_crossEtTowerX (a : s+i'=i) (b : t+j'=j) (d : (s+t)+k'=k) :
    (crossEtTowerX F p h).Maps (crossEtTowerX F p (k := k') (by omega))
      (X.shiftEtTowerX F p a) (Cx.sign (t*i') • Y.shiftEtTowerX F p b)
      (((X ⊗ Y).shiftEtTowerX F p d).comp (pullEtTowerX F p k
        (tensorShift (MonoidalCategory.tensor C) X Y s t).inv)) := by
  intro n x y
  rw [ATower.Hom.zsmul_f, AddMonoidHom.zsmul_apply, map_zsmul]
  exact shiftEX_crossEX F _ h a b d x y

lemma shiftEtTowerX_crossEtTowerX_left (a : s+i'=i) (d : s+k'=k) :
    (crossEtTowerX F p h).Maps (crossEtTowerX F p (k := k') (by omega))
      (X.shiftEtTowerX F p a) (.id _)
      (((X ⊗ Y).shiftEtTowerX F p d).comp (pullEtTowerX F p k
        (tensorShiftLeft (MonoidalCategory.tensor C) X Y s).inv)) :=
  fun _ => shiftEX_crossEX_left F _ h a d

lemma shiftEtTowerX_crossEtTowerX_right (b : t+j'=j) (d : t+k'=k) :
    (crossEtTowerX F p h).Maps (crossEtTowerX F p (k := k') (by omega))
      (.id _) (Cx.sign (t*i) • Y.shiftEtTowerX F p b)
      (((X ⊗ Y).shiftEtTowerX F p d).comp (pullEtTowerX F p k
        (tensorShiftRight (MonoidalCategory.tensor C) X Y t).inv)) := by
  intro n x y
  rw [ATower.Hom.zsmul_f, AddMonoidHom.zsmul_apply, map_zsmul]
  exact shiftEX_crossEX_right F _ h b d x y

variable {S : Scheme.{0}} {A B : Cell (SFT S)}

@[simp] abbrev crossETZ :
    A.ETZ p i →ₗ[ℤ_[p]] B.ETZ p j →ₗ[ℤ_[p]] (A ⊗ B).ETZ p k :=
  crossETZX (SFT.forget S) p h

@[simp] abbrev crossET :
    A.ET p i →ₗ[ℚ_[p]] B.ET p j →ₗ[ℚ_[p]] (A ⊗ B).ET p k :=
  crossETX (SFT.forget S) p h

end Cell
end OAI.NumberTheory.Transcendence
