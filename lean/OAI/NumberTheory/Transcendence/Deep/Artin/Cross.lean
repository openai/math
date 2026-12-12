module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS
public import OAI.NumberTheory.Transcendence.Deep.Et.Cup

/-!
# Completed comparison isomorphisms and products

`BETZ` and `BET` are the base change maps with source Betti cohomology
over ℤ and ℚ. We give the resulting isomorphisms:
* `BETIsoZ` between Betti cohomology over ℤp and étale integral
  p-adic cohomology;
* `BETIso` between Betti cohomology over ℚp and étale rational
  p-adic cohomology.

Thus even without inverting p, comparison identifies the étale groups
(by definition, limits of étale groups with mod pⁿ coefficients)
with Betti groups computed directly with ℤp coefficients.

Also, all our comparison maps respect products. We use both the
absolute cup product and the cell-level Künneth product (including
for ℤp coefficients).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Deep

section

-- Defeq fences
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx
attribute [local implicit_reducible] SFT.forget

namespace Cell

variable [ArtinKit]
    {K L : Type} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L]
    (X : Cell (SchFT K)) {Y : Cell (SchFT L)}
    (s : (Sp K).pt ℂ) {t : (Sp L).pt ℂ}
    (p : ℕ) [Fact p.Prime]
    (i : ℤ) {j : ℤ}

def BETIsoZ : X.HB s ℤ_[p] i ≃ₗ[ℤ_[p]] X.ETZ p i :=
  (X.isBaseChange_castB s i ℤ ℤ_[p]).equiv.symm.trans
    (X.isBaseChange_BETZ s p i).equiv

def BETIso : X.HB s ℚ_[p] i ≃ₗ[ℚ_[p]] X.ET p i :=
  (X.isBaseChange_castB s i ℚ ℚ_[p]).equiv.symm.trans
    (X.isBaseChange_BET s p i).equiv

lemma BETIsoZ_castB (x) :
    X.BETIsoZ s p i (X.castB s i ℤ ℤ_[p] x) = X.BETZ s p i x := by
  let e := (X.isBaseChange_castB s i ℤ ℤ_[p]).equiv
  let f := (X.isBaseChange_BETZ s p i).equiv
  change f (e.symm (X.castB s i ℤ ℤ_[p] x)) = _
  exact (congrArg f ((X.isBaseChange_castB s i ℤ ℤ_[p]).equiv_symm_apply x)).trans
    (((X.isBaseChange_BETZ s p i).equiv_tmul 1 x).trans (one_smul _ _))

lemma BETIso_castB (x) :
    X.BETIso s p i (X.castB s i ℚ ℚ_[p] x) = X.BET s p i x := by
  rw [BETIso, LinearEquiv.trans_apply, IsBaseChange.equiv_symm_apply,
    IsBaseChange.equiv_tmul, one_smul]

attribute [irreducible] BETIsoZ BETIso

lemma BETIso_castB_int (x) :
    X.BETIso s p i (X.castB s i ℤ ℚ_[p] x) = (X.etTower p i).toRat (X.BETZ s p i x) := by
  rw [← X.castB_castB s i ℤ ℚ ℚ_[p], BETIso_castB, BET_castB]

lemma BETIso_toRat (x) :
    X.BETIso s p i (X.castB s i ℤ_[p] ℚ_[p] x) =
      (X.etTower p i).toRat (X.BETIsoZ s p i x) := by
  induction x using (X.isBaseChange_castB s i ℤ ℤ_[p]).inductionOn with

  | tmul x => rw [castB_castB, BETIso_castB_int, BETIsoZ_castB]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x hx => rw [map_smul, LinearMapClass.map_smul_of_tower, hx, map_smul, map_smul]

lemma EB_BETIsoZ (x) (n : ℕ) :
    X.EB s (ZMod (p^n)) i ((X.BETIsoZ s p i x) n) =
      X.castB s i ℤ_[p] (ZMod (p^n)) x := by
  induction x using (X.isBaseChange_castB s i ℤ ℤ_[p]).inductionOn with

  | tmul x => rw [castB_castB, BETIsoZ_castB, EB_BETZ]
  | add x y hx hy =>
    rw [map_add, map_add, ATower.Lim.add_apply, map_add, hx, hy]
  | smul a x hx =>
    rw [map_smul, map_smul, ATower.Lim.smul_apply, EB_smul, hx]

lemma BETIsoZ_eq (x y) :
    X.BETIsoZ s p i x = y ↔
      ∀ n : ℕ, X.EB s (ZMod (p^n)) i (y n) = X.castB s i ℤ_[p] (ZMod (p^n)) x := by
  refine ⟨by rintro rfl; exact EB_BETIsoZ X s p i x, fun h => ATower.Lim.ext fun n => ?_⟩
  exact (ArtinKit.EB X s (p^n) i).1 ((X.EB_BETIsoZ s p i x n).trans (h n).symm)

namespace BETOp
variable {X s p i}
    {op : ∀ (A : Type) [CommRing A], Y.HB t A j →ₗ[A] X.HB s A i}
    {et : (Y.etTower p j).Hom (X.etTower p i)}

lemma isoZ (h : BETOp op et) (x) :
    X.BETIsoZ s p i (op ℤ_[p] x) = et.lim (Y.BETIsoZ t p j x) := by
  induction x using (Y.isBaseChange_castB t j ℤ ℤ_[p]).inductionOn with

  | tmul x => rw [← h.cast, BETIsoZ_castB, BETIsoZ_castB, h.lim]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]

lemma iso (h : BETOp op et) (x) :
    X.BETIso s p i (op ℚ_[p] x) = et.rat (Y.BETIso t p j x) := by
  induction x using (Y.isBaseChange_castB t j ℤ ℚ_[p]).inductionOn with

  | tmul x => rw [← h.cast, BETIso_castB_int, BETIso_castB_int, et.rat_toRat, h.lim]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]

end BETOp

variable {X} {Z : Cell (SchFT K)}

variable {s} in
lemma Along.BETIsoZ_pullB {u : Sp K ⟶ Sp L} (f : Along X Y u)
    (p : ℕ) [Fact p.Prime] (i : ℤ) (h : u.pt s = t) (x) :
    X.BETIsoZ s p i (f.pullB ℤ_[p] i h x) = f.pullETZ p i (Y.BETIsoZ t p i x) :=
  (f.BETOp_pullB p i h).isoZ x

lemma BETIsoZ_pullB (f : X ⟶ Z) (x) :
    X.BETIsoZ s p i (pullB s ℤ_[p] i f x) =
      pullETZX (SFT.forget _) p i f (Z.BETIsoZ s p i x) :=
  (BETOp_pullB s p i f).isoZ x

variable {i} in
lemma BETIsoZ_δB (f : X ⟶ Z) (e : i+1=j) (x) :
    (cone f).BETIsoZ s p j (δB s ℤ_[p] f e x) =
      δETZX (SFT.forget _) p f e (X.BETIsoZ s p i x) :=
  (BETOp_delta s p f e).isoZ x

variable (X) {i} in
lemma BETIsoZ_shiftB {d} (e : d+j=i) (x) :
    X.BETIsoZ s p j (X.shiftB s ℤ_[p] e x) =
      X.shiftETZX (SFT.forget _) p e ((X.shift d).BETIsoZ s p i x) :=
  (X.BETOp_shift s p e).isoZ x

variable {s} in
lemma Along.BETIso_pullB {u : Sp K ⟶ Sp L} (f : Along X Y u)
    (p : ℕ) [Fact p.Prime] (i : ℤ) (h : u.pt s = t) (x) :
    X.BETIso s p i (f.pullB ℚ_[p] i h x) = f.pullET p i (Y.BETIso t p i x) :=
  (f.BETOp_pullB p i h).iso x

lemma BETIso_pullB (f : X ⟶ Z) (x) :
    X.BETIso s p i (pullB s ℚ_[p] i f x) =
      pullETX (SFT.forget _) p i f (Z.BETIso s p i x) :=
  (BETOp_pullB s p i f).iso x

variable {i} in
lemma BETIso_δB (f : X ⟶ Z) (e : i+1=j) (x) :
    (cone f).BETIso s p j (δB s ℚ_[p] f e x) =
      δETX (SFT.forget _) p f e (X.BETIso s p i x) :=
  (BETOp_delta s p f e).iso x

variable (X) {i} in
lemma BETIso_shiftB {d} (e : d+j=i) (x) :
    X.BETIso s p j (X.shiftB s ℚ_[p] e x) =
      X.shiftETX (SFT.forget _) p e ((X.shift d).BETIso s p i x) :=
  (X.BETOp_shift s p e).iso x

end Cell
end

/-! ## Products -/

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
attribute [local irreducible] CxSh.Pairing.onCochains
attribute [local implicit_reducible] SFT.forget

variable {S : Scheme.{0}} {i j k : ℤ}
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {R : Type} [CommRing R]

namespace Arch

lemma cup_relCompare {X : Scheme.{0}} (π : X ⟶ S) (s : S.pt ℂ) (p : A →+ B →+ C) :
    (Et.cup X p).Maps (Betti.sheafPair (π.An s) p)
      (relCompare π s A) (relCompare π s B) (relCompare π s C) := by
  unfold relCompare
  split
  · have h : (Et.coeffCup X p).MapsArrow
        (CxSh.Pairing.const (TopSite (π.An s)) (Cx.single.pairing (zero_add 0) p))
        (.const (rel π s) (.id _)) (.const (rel π s) (.id _)) (.const (rel π s) (.id _)) :=
      ⟨rfl,rfl,fun _ _ _ _ _ _ _ => rfl⟩
    exact h.rg
  · intro i j k h x y
    simp

lemma cup_cmp (s : S.pt ℂ) (p : A →+ B →+ C) :
    (Et.viaCup (SFT.forget S) p).Maps (Betti.theoryViaCup (SFT.anFunctor s) p)
      (cmp s A) (cmp s B) (cmp s C) :=
  fun U => cup_relCompare U.unop.π s p

variable [ZigComparison]

lemma EB_cup (X : SFT S) (s : S.pt ℂ) (p : A →+ B →+ C) (h : i+j=k) (x y) :
    EB X.π s C k ((Et.cup X.X p).H h x y) =
      (Betti.cup (X.pt s) p).H h (EB X.π s A i x) (EB X.π s B j y) := by
  rw [EB_eq X, (cup_relCompare X.π s p).H]
  exact (zig_EB X s x).cup (zig_EB X s y) p h

lemma EB_cupH (X : SFT S) (s : S.pt ℂ) (h : i+j=k) (x y) :
    EB X.π s R k (Et.cupH h x y) = Betti.cupH h (EB X.π s R i x) (EB X.π s R j y) :=
  EB_cup X s (AddMonoidHom.mul : R →+ R →+ R) h x y

end Arch

open MonoidalCategory

namespace Cell

section

attribute [local irreducible] Cell.coh Cell.cohNat

variable [ZigComparison] {X Y : Cell (SFT S)}

lemma EB_cross (s : S.pt ℂ) (p : A →+ B →+ C) (h : i+j=k) (x y) :
    (X ⊗ Y).EB s C k (((Et.viaCup (SFT.forget S) p).cross.cell X Y).H h x y) =
      ((Betti.viaCup (SFT.anFunctor s) p).cross.cell X Y).H h
        (X.EB s A i x) (Y.EB s B j y) := by
  rw [EB_eq]
  erw [(Arch.cup_cmp s p).cross.cell.H]
  exact (X.zig_EB s x).cross (Y.zig_EB s y) p h

lemma EB_crossHet (s : S.pt ℂ) (h : i+j=k) (x y) :
    (X ⊗ Y).EB s R k (crossHet R h x y) =
      crossB s R h (X.EB s R i x) (Y.EB s R j y) :=
  EB_cross s (AddMonoidHom.mul : R →+ R →+ R) h x y

end

-- Private spelling of castB_crossB in Geo.Gauge.Complex.
private lemma cast_cross {X Y : Cell (SFT S)} (s : S.pt ℂ)
    (R D : Type) [CommRing R] [CommRing D] [Algebra R D]
    (h : i+j=k) (x y) :
    (X ⊗ Y).castB s k R D (crossB s R h x y) =
      crossB s D h (X.castB s i R D x) (Y.castB s j R D y) :=
  postS_crossS (SFT.anFunctor s) R (algebraMap R D) h x y

attribute [local instance] addCommGroupForEtTower

variable [ArtinKit] {K : Type} [Field K] [IsAlgClosed K] {X Y : Cell (SchFT K)}
  (s : (Sp K).pt ℂ) (p : ℕ) [Fact p.Prime]

lemma BETIsoZ_crossB (h : i+j=k) (x y) :
    (X ⊗ Y).BETIsoZ s p k (crossB s ℤ_[p] h x y) =
      crossETZ p h (X.BETIsoZ s p i x) (Y.BETIsoZ s p j y) := by
  rw [BETIsoZ_eq]
  intro n
  change (X ⊗ Y).EB _ _ _
    (crossHet (ZMod (p^n)) h ((X.BETIsoZ s p i x) n) ((Y.BETIsoZ s p j y) n)) = _
  rw [EB_crossHet, EB_BETIsoZ, EB_BETIsoZ, cast_cross]

lemma BETZ_crossB (h : i+j=k) (x y) :
    (X ⊗ Y).BETZ s p k (crossB s ℤ h x y) =
      crossETZ p h (X.BETZ s p i x) (Y.BETZ s p j y) := by
  rw [← BETIsoZ_castB, cast_cross, BETIsoZ_crossB, BETIsoZ_castB, BETIsoZ_castB]

lemma BETIso_crossB (h : i+j=k) (x y) :
    (X ⊗ Y).BETIso s p k (crossB s ℚ_[p] h x y) =
      crossET p h (X.BETIso s p i x) (Y.BETIso s p j y) := by
  induction x using (X.isBaseChange_castB s i ℤ ℚ_[p]).inductionOn with

  | add _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, map_add,
      map_add, LinearMap.add_apply]
  | smul _ _ hx => rw [map_smul, LinearMap.smul_apply, map_smul, hx, map_smul, map_smul,
      LinearMap.smul_apply]
  | tmul x =>
    induction y using (Y.isBaseChange_castB s j ℤ ℚ_[p]).inductionOn with

    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, map_add]
    | smul _ _ hy => rw [map_smul, map_smul, hy, map_smul, map_smul]
    | tmul y =>
      rw [← cast_cross, BETIso_castB_int, BETIso_castB_int, BETIso_castB_int, BETZ_crossB]
      exact ((crossEtTowerX (SFT.forget _) p h).rat_toRat _ _).symm

lemma BET_crossB (h : i+j=k) (x y) :
    (X ⊗ Y).BET s p k (crossB s ℚ h x y) =
      crossET p h (X.BET s p i x) (Y.BET s p j y) := by
  rw [← BETIso_castB, cast_cross, BETIso_crossB, BETIso_castB, BETIso_castB]

end Cell

/-! ## Single-scheme formulations -/

namespace Arch

open Cell (single singleB singleETZX singleETX)

attribute [local instance] Cell.addCommGroupForEtTower

variable [ArtinKit]
    {K L : Type} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L]
    (X : SchFT K) (s : (Sp K).pt ℂ)
    (p : ℕ) [Fact p.Prime]

def BETIsoZ (i : ℤ) :
    Betti.cohom ℤ_[p] (X.pt s) i ≃ₗ[ℤ_[p]] Et.cohomZ X.X p i :=
  (singleB s ℤ_[p] i X).symm.trans (((single X).BETIsoZ s p i).trans
    (singleETZX (SFT.forget _) p i X))

def BETIso (i : ℤ) :
    Betti.cohom ℚ_[p] (X.pt s) i ≃ₗ[ℚ_[p]] Et.cohomQ X.X p i :=
  (singleB s ℚ_[p] i X).symm.trans (((single X).BETIso s p i).trans
    (singleETX (SFT.forget _) p i X))

lemma BETIsoZ_singleB (i : ℤ) (x) :
    BETIsoZ X s p i (singleB s ℤ_[p] i X x) =
      singleETZX (SFT.forget _) p i X ((single X).BETIsoZ s p i x) := by
  rw [BETIsoZ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl

lemma BETIso_singleB (i : ℤ) (x) :
    BETIso X s p i (singleB s ℚ_[p] i X x) =
      singleETX (SFT.forget _) p i X ((single X).BETIso s p i x) := by
  rw [BETIso, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; rfl

attribute [irreducible] BETIsoZ BETIso

omit [ArtinKit] [IsAlgClosed K] in
private lemma extend_singleB (R D : Type) [CommRing R] [CommRing D] [Algebra R D]
    (i : ℤ) (x) :
    Betti.extendH R D _ i (singleB s R i X x) =
      singleB s D i X ((single X).castB s i R D x) :=
  (Cell.singleS_postS (SFT.anFunctor s) R (algebraMap R D).toAddMonoidHom x).symm

lemma BETIso_toRat (i : ℤ) (x) :
    BETIso X s p i (Betti.extendH ℤ_[p] ℚ_[p] _ i x) =
      (Et.tower X.X p i).toRat (BETIsoZ X s p i x) := by
  obtain ⟨x,rfl⟩ := (singleB s ℤ_[p] i X).surjective x
  rw [extend_singleB, BETIso_singleB, BETIsoZ_singleB,
    Cell.BETIso_toRat, Cell.singleETX_apply, ATower.Hom.rat_toRat]
  rfl

lemma EB_BETIsoZ (i : ℤ) (x) (n : ℕ) :
    EB X.π s (ZMod (p^n)) i ((BETIsoZ X s p i x) n) =
      Betti.extendH ℤ_[p] (ZMod (p^n)) _ i x := by
  obtain ⟨x,rfl⟩ := (singleB s ℤ_[p] i X).surjective x
  rw [BETIsoZ_singleB, extend_singleB]
  change EB _ _ _ _ (Cell.singleEX (SFT.forget _) (ZMod (p^n)) i X
    (((single X).BETIsoZ s p i x) n)) = _
  rw [Cell.EB_singleEX, Cell.EB_BETIsoZ]

lemma BETIsoZ_eq (i : ℤ) (x y) :
    BETIsoZ X s p i x = y ↔
      ∀ n : ℕ, EB X.π s (ZMod (p^n)) i (y n) =
        Betti.extendH ℤ_[p] (ZMod (p^n)) _ i x := by
  refine ⟨by rintro rfl; exact EB_BETIsoZ X s p i x, fun h => ATower.Lim.ext fun n => ?_⟩
  exact (bijective_EB X s (p^n) i).1 ((EB_BETIsoZ X s p i x n).trans (h n).symm)

private lemma exists_from_integral (x : Betti.cohom ℚ_[p] (X.pt s) i) :
    ∃ r : ℚ_[p], ∃ y, x = r • Betti.extendH ℤ_[p] ℚ_[p] _ i y := by
  obtain ⟨r,y,e⟩ := (Et.tower X.X p i).exists_smul_toRat (BETIso X s p i x)
  obtain ⟨y,rfl⟩ := (BETIsoZ X s p i).surjective y
  rw [← BETIso_toRat, ← map_smul] at e
  exact ⟨r,y,(BETIso X s p i).injective e⟩

section

variable (Y : SchFT L) {s} {t : (Sp L).pt ℂ}

lemma BETIsoZ_square (g : X.X ⟶ Y.X) (c : C(X.pt s, Y.pt t))
    (h : ∀ x, g.pt x.val = (c x).val) (x) :
    BETIsoZ X s p i (Betti.pullH ℤ_[p] c i x) =
      Et.pullZ p i g (BETIsoZ Y t p i x) := by
  rw [BETIsoZ_eq]
  intro n
  rw [Betti.extendH_pullH]
  exact (EB_square X Y g c h ((BETIsoZ Y t p i x) n)).trans
    (congrArg _ (EB_BETIsoZ Y t p i x n))

lemma BETIso_square (g : X.X ⟶ Y.X) (c : C(X.pt s, Y.pt t))
    (h : ∀ x, g.pt x.val = (c x).val) (x) :
    BETIso X s p i (Betti.pullH ℚ_[p] c i x) =
      Et.pullQ p i g (BETIso Y t p i x) := by
  obtain ⟨r,x,rfl⟩ := exists_from_integral Y t p x
  simp only [map_smul]
  rw [← Betti.extendH_pullH, BETIso_toRat, BETIso_toRat,
    BETIsoZ_square X p Y g c h, Et.pullQ, ATower.Hom.rat_toRat]

end

variable {X} in
lemma BETIsoZ_pullH {Y : SchFT K} (f : X ⟶ Y) (x) :
    BETIsoZ X s p i (Betti.pullH ℤ_[p] (f.an s) i x) =
      Et.pullZ p i f.hom (BETIsoZ Y s p i x) :=
  BETIsoZ_square X p Y f.hom (f.an s) (fun _ => rfl) x

variable {X} in
lemma BETIso_pullH {Y : SchFT K} (f : X ⟶ Y) (x) :
    BETIso X s p i (Betti.pullH ℚ_[p] (f.an s) i x) =
      Et.pullQ p i f.hom (BETIso Y s p i x) :=
  BETIso_square X p Y f.hom (f.an s) (fun _ => rfl) x

lemma BETIsoZ_cupH (h : i+j=k) (x y) :
    BETIsoZ X s p k (Betti.cupH h x y) =
      Et.cupZ p h (BETIsoZ X s p i x) (BETIsoZ X s p j y) := by
  rw [BETIsoZ_eq]
  intro n
  change EB _ _ _ _ (Et.cupH h ((BETIsoZ X s p i x) n) ((BETIsoZ X s p j y) n)) = _
  rw [EB_cupH X, EB_BETIsoZ, EB_BETIsoZ, Betti.extendH_cupH]

lemma BETIso_cupH (h : i+j=k) (x y) :
    BETIso X s p k (Betti.cupH h x y) =
      Et.cupQ p h (BETIso X s p i x) (BETIso X s p j y) := by
  obtain ⟨r,x,rfl⟩ := exists_from_integral X s p x
  obtain ⟨t,y,rfl⟩ := exists_from_integral X s p y
  simp only [map_smul, LinearMap.smul_apply]
  rw [← Betti.extendH_cupH, BETIso_toRat, BETIso_toRat, BETIso_toRat,
    BETIsoZ_cupH, Et.cupQ, ATower.BiHom.rat_toRat]

lemma BETIsoZ_constClass (x) :
    BETIsoZ X s p 0 (Betti.constClass _ x) =
      (Et.constTower X.X p).lim (ATower.baseLift p x) := by
  rw [BETIsoZ_eq]
  intro n
  rw [ATower.Hom.lim_apply, Et.constTower_f, EB_constClass X, Betti.extendH_constClass]
  rfl

lemma BETIso_constClass_one :
    BETIso X s p 0 (Betti.constClass _ 1) =
      (Et.constTower X.X p).rat ((ATower.base p).toRat (ATower.baseLift p 1)) := by
  rw [ATower.Hom.rat_toRat, ← BETIsoZ_constClass X s p, ← BETIso_toRat,
    Betti.extendH_constClass, map_one (algebraMap ℤ_[p] ℚ_[p])]

end Arch
end OAI.NumberTheory.Transcendence
