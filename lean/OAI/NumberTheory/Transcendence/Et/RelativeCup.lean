module

public import OAI.NumberTheory.Transcendence.Et.RelativeFiber
public import OAI.NumberTheory.Transcendence.Deep.Et.Cup
public import OAI.NumberTheory.Transcendence.Geo.Affine.Excision
public import OAI.NumberTheory.Transcendence.Geo.Topos.SubcomplexPairing
public import OAI.NumberTheory.Transcendence.Deep.PBC.ExcSpec

/-!
# External product compatibility of the two models for relative étale cohomology

This compares

* pulling back and cupping cochains with support condition
  (using extension by zero), and
* cell cross product, defined directly on cells in all generality,
  specialized to pair cells. Here one must identify cohomology of
  the tensor cell with that of the product pair via excision, as
  usual. The comparison is already strict on cochains in the direction
  from product pair to tensor cell.

We prove the comparison generally; for the actual isomorphism used in
this explanation (mapping to tensor cell *and back*), we specialize
to pairs in SFT, closed immersion case, torsion coefficients.

This compatibility is corroborating, not required to define or use
the cell product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Et.SchPair

open AlgebraicGeometry CategoryTheory

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

attribute [local instance] Cell.addCommGroupForEtTower

universe u
variable {P Q T : SchPair}

abbrev preimage (P : SchPair) {X : Scheme.{0}} (f : X ⟶ P.X) : SchPair where
  X := X
  boundary := f ⁻¹' P.boundary
  closed := P.closed.preimage f.continuous

abbrev preimageHom (P : SchPair) {X : Scheme.{0}} (f : X ⟶ P.X) : (P.preimage f).Hom P :=
  ⟨f, fun _ h => h⟩

lemma Hom.ι_rg_square (a : P.Hom Q) (R : Type u) [Ring R] :
    (P.sub R).ι.rg.comp (a.arrow R).rg =
      (Et.pull R a.map).comp (Q.sub R).ι.rg := by
  rw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, Et.pull, ← CxSh.Arrow.rg_comp,
    ← CxSh.Arrow.rg_comp, Hom.arrow, CxSh.Arrow.ι_restrict]

lemma Hom.arrow_linear (a : P.Hom Q) (R : Type u) [Ring R] :
    (a.arrow R).Linear R :=
  fun _ _ _ _ => rfl

structure CupDatum (P Q T : SchPair) where
  fst : T.X ⟶ P.X
  snd : T.X ⟶ Q.X
  cover : T.boundary ⊆ fst ⁻¹' P.boundary ∪ snd ⁻¹' Q.boundary

namespace CupDatum

variable (d : CupDatum P Q T) (R : Type u) [CommRing R]

lemma mapsTo :
    (coeffCupMul T.X R).MapsTo
      ((P.preimage d.fst).sub R) ((Q.preimage d.snd).sub R) (T.sub R) := by
  intro p i j k h x y hx hy hp
  rcases d.cover (not_not.mp hp) with hP | hQ
  · rw [hx (not_not.mpr hP)]
    simp
  · rw [hy (not_not.mpr hQ)]
    simp

def cochainPairing :
    Cx.Pairing (P.F R).Rsections (Q.F R).Rsections (T.F R).Rsections :=
  ((coeffCupMul T.X R).restrict (d.mapsTo R)).rg.pre
    ((P.preimageHom d.fst).arrow R).rg
    ((Q.preimageHom d.snd).arrow R).rg

local instance preimageSubStable (P T : SchPair) (f : T.X ⟶ P.X) :
    CxSh.Subcomplex.Stable (X := coeff R T.X) ((P.preimage f).sub R) R :=
  inferInstanceAs (((P.preimage f).sub R).Stable R)

lemma bilinear : (d.cochainPairing R).Bilinear R :=
  (coeffCupMul_bilinear.restrict (d.mapsTo R)).rg.pre
    ((P.preimageHom d.fst).arrow_linear R).rg
    ((Q.preimageHom d.snd).arrow_linear R).rg

lemma maps :
    (d.cochainPairing R).Maps (cupMul T.X R)
      ((pull R d.fst).comp (P.sub R).ι.rg)
      ((pull R d.snd).comp (Q.sub R).ι.rg)
      (T.sub R).ι.rg := by
  rw [← (P.preimageHom d.fst).ι_rg_square R,
    ← (Q.preimageHom d.snd).ι_rg_square R]
  intro i j k h x y
  exact (CxSh.Pairing.maps_restrict _ (d.mapsTo R)).rg h
    (((P.preimageHom d.fst).arrow R).rg.f i x)
    (((Q.preimageHom d.snd).arrow R).rg.f j y)

variable {i j k : ℤ}

def cup (h : i+j=k) : P.H R i →ₗ[R] Q.H R j →ₗ[R] T.H R k :=
  (d.cochainPairing R).HLinear (d.bilinear R) h

lemma cup_eq (h : i+j=k) (x : P.H R i) (y : Q.H R j) :
    d.cup R h x y = (d.cochainPairing R).H h x y := rfl

lemma π_cup (h : i+j=k) (x : P.H R i) (y : Q.H R j) :
    T.π R k (d.cup R h x y) =
      cupH h (pullH R d.fst i (P.π R i x)) (pullH R d.snd j (Q.π R j y)) := by
  rw [π_apply, cup_eq, (d.maps R).H, Cx.Hom.comp_H, Cx.Hom.comp_H]
  rfl

section Post
variable {R} {S : Type*} [CommRing S] (a : R →+* S)

lemma post_square (P : SchPair) :
    (Et.post P.X a.toAddMonoidHom).comp (P.sub R).ι.rg =
      (P.sub S).ι.rg.comp (P.postMap a.toAddMonoidHom).rg := by
  rw [Et.post, ← CxSh.Hom.rg_comp, ← CxSh.Hom.rg_comp]
  rfl

lemma maps_post :
    (d.cochainPairing R).Maps (d.cochainPairing S)
      (P.postMap a.toAddMonoidHom).rg
      (Q.postMap a.toAddMonoidHom).rg
      (T.postMap a.toAddMonoidHom).rg := by
  intro i j k h x y
  apply (T.sub S).shortExact.rg.inj k
  rw [← Cx.square_f_apply (post_square a T),
    d.maps R, d.maps S, cupMul_post a]
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  rw [Cx.square_f_apply (post_pull _ _), Cx.square_f_apply (post_pull _ _),
    Cx.square_f_apply (post_square a P), Cx.square_f_apply (post_square a Q)]

lemma post_cup (h : i+j=k) (x : P.H R i) (y : Q.H R j) :
    T.post a.toAddMonoidHom k (d.cup R h x y) =
      d.cup S h (P.post a.toAddMonoidHom i x) (Q.post a.toAddMonoidHom j y) :=
  (d.maps_post a).H h x y

end Post

variable (p : ℕ) [Fact p.Prime]

def cupTower (h : i+j=k) : (P.tower p i).BiHom (Q.tower p j) (T.tower p k) where
  f n := toBiAdd (d.cup (ZMod (p^n)) h)
  comm hn := d.post_cup (ZMod.castHom (pow_dvd_pow p hn) _) h

lemma cupTower_f_apply (h : i+j=k) (n : ℕ) (x y) :
    (d.cupTower p h).f n x y = d.cup (ZMod (p^n)) h x y := rfl

end CupDatum

/-! ## Comparison of external products -/

open MonoidalCategory CartesianMonoidalCategory

section Comparison

variable {D : Type*} [Category* D] [CartesianMonoidalCategory D]
    {X Y X' Y' : D} {s : X' ⟶ X} {t : Y' ⟶ Y}
    (b : Cell.PairBoundary (MonoidalCategory.tensor D) s t)
    (F : D ⥤ Scheme.{0})
    [IsClosedImmersion (F.map s)] [IsClosedImmersion (F.map t)]
    [IsClosedImmersion (F.map b.toI)]

/-- Condition for a product on the extension-by-zero cohomologies. -/
def Covers : Prop :=
  Set.range (F.map b.toI) ⊆
    F.map (fst X Y) ⁻¹' (pair F s).boundary ∪
    F.map (snd X Y) ⁻¹' (pair F t).boundary

def external (h : Covers b F) :
    CupDatum (pair F s) (pair F t) (pair F b.toI) where
  fst := F.map (fst X Y)
  snd := F.map (snd X Y)
  cover := h

variable (h : Covers b F) (R : Type u) [CommRing R]

lemma maps_external :
    ((external b F h).cochainPairing R).Maps
      ((cross F R).cell (Cell.pair s) (Cell.pair t))
      (toCell R F s) (toCell R F t)
      ((Cell.pull (via F R) b.tensorToPair).comp (toCell R F b.toI)) := by
  intro i j k e x y
  rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply]
  apply Cell.coh_ext'
  rintro ⟨(⟨⟨⟩⟩ | ⟨⟨⟩⟩), (⟨⟨⟩⟩ | ⟨⟨⟩⟩)⟩ q eq
  · obtain rfl : q = i-1+(j-1) := by change 1+1+q=k at eq; omega
    rw [Cell.val_pull, Cx.Cross.val_cell' _ e _ _ _ _ (add_sub_cancel 1 i) rfl,
      val_toCell_inl]
    simp [b.tensorToPair_ll]
  · obtain rfl : q = k-1 := by change 1+0+q=k at eq; omega
    rw [b.tensorToPair_row_lr.val_pull, Cx.Cross.val_cell' _ e _ _ _ _ (add_sub_cancel 1 i)
      (show i-1+j=k-1 by omega), val_toCell_inl, val_toCell_inl]
    simp
  · obtain rfl : q = k-1 := by change 0+1+q=k at eq; omega
    rw [b.tensorToPair_row_rl.val_pull, Cx.Cross.val_cell' _ e _ _ _ _ (zero_add i)
      (show i+(j-1)=k-1 by omega), val_toCell_inl, val_toCell_inl]
    simp
  · obtain rfl : q = k := by change 0+0+q=k at eq; omega
    rw [b.tensorToPair_row_rr.val_pull, val_toCell_inr,
      Cx.Cross.val_cell' _ e _ _ _ _ (zero_add i) e, val_toCell_inr, val_toCell_inr]
    simp
    exact (external b F h).maps R e x y

variable {i j k : ℤ}

lemma pairCellMap_external (e : i+j=k) (x : (pair F s).H R i) (y : (pair F t).H R j) :
    Cell.pullEX F R k b.tensorToPair (pairCellMap R F b.toI k
        ((external b F h).cup R e x y)) =
      Cell.crossEX F R e (pairCellMap R F s i x) (pairCellMap R F t j y) := by
  have he := (maps_external b F h R).H e x y
  rw [Cx.Hom.comp_H] at he
  exact he

lemma pairTowerMap_external (p : ℕ) [Fact p.Prime] (e : i+j=k) :
    ((external b F h).cupTower p e).Maps (Cell.crossEtTowerX F p e)
      (pairTowerMap F s p i) (pairTowerMap F t p j)
      ((Cell.pullEtTowerX F p k b.tensorToPair).comp (pairTowerMap F b.toI p k)) :=
  fun n x y => pairCellMap_external b F h (ZMod (p^n)) e x y

end Comparison

section SFT

attribute [local implicit_reducible] SFT.prodFunctor SFT.forget

variable {S : Scheme.{0}} {X Y X' Y' : SFT S} {s : X' ⟶ X} {t : Y' ⟶ Y}
    [hs : IsClosedImmersion s.hom] [ht : IsClosedImmersion t.hom]
    {b : Cell.PairBoundary (SFT.prodFunctor S) s t} (hb : b.IsUnion)

include hb

lemma covers_of_isUnion : @Covers _ _ _ _ _ _ _ _ _ b (SFT.forget S) hs ht := by
  rintro _ ⟨z,rfl⟩
  rcases hb.cover z with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · left
    have w : (b.left ≫ b.toI) ≫ X.fst Y = X'.fst Y ≫ s := by
      rw [b.left_fac]; exact SFT.prodMap_fst _ _
    exact ⟨_, congrArg (fun g => g.hom z) w.symm⟩
  · right
    have w : (b.right ≫ b.toI) ≫ X.snd Y = X.snd Y' ≫ t := by
      rw [b.right_fac]; exact SFT.prodMap_snd _ _
    exact ⟨_, congrArg (fun g => g.hom z) w.symm⟩

lemma qiso_tensorToPair [EtExcision.{u}] (A : Type u) [AddCommGroup A]
    (ha : IsAddTorsion A) :
    (Cell.pull (via (SFT.forget S) A) b.tensorToPair).Qiso :=
  b.pull_tensorToPair_qiso _ (EtExcision.isCart b.pullback (.inl hb.properExcision) ha).qiso

lemma bijective_tensorToPair [EtExcision.{0}] (p : ℕ) [Fact p.Prime] (i : ℤ) (n : ℕ) :
    Function.Bijective ((Cell.pullEtTowerX (SFT.forget S) p i b.tensorToPair).f n) :=
  qiso_tensorToPair hb (ZMod (p^n)) isAddTorsion_of_finite i

end SFT

end OAI.NumberTheory.Transcendence.Et.SchPair
