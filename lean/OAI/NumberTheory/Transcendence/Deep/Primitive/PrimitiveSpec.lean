module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValEt
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle
public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement
public import OAI.NumberTheory.Transcendence.Geo.ModSh.QuotientRing
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT

/-!
# Primitive comparison: statement

Input for an integral construction of p-adic periods (paper 1).
See `PrimitiveComparison`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep

namespace ValSite

variable {X Y Z : PairScheme}

/-- The valuation-site coefficient in primitive comparison. -/
abbrev smallMod (X : PairScheme) (n : ℕ) := (small X).mod n

@[implicit_reducible]
def smallModMap (f : X ⟶ Y) (n : ℕ) :
    RingSh.Map (map f) (smallMod Y n) (smallMod X n) where
  stalk p := .id _
  good := by
    apply Sheets.Map.of_surjective
      ((map f).pull_map ((small Y).mkMod n).good)
      (fun _ => (small Y).mkMod_surjective n _)
    exact ((small X).mkMod n).good.comp (scaleMap .small f).good

lemma smallModMap_stalk (f : X ⟶ Y) (n : ℕ) (p : (ValSite X).pt) :
    smallModMap f n p = RingHom.id _ := rfl

@[implicit_reducible]
def smallModArrow (f : X ⟶ Y) (n : ℕ) :
    (smallMod Y n).toAbSh.Arrow (smallMod X n).toAbSh where
  base := map f
  app _ := .id _
  map := (smallModMap f n).good

lemma smallModArrow_base (f : X ⟶ Y) (n : ℕ) : (smallModArrow f n).base = map f := rfl

lemma smallModArrow_app (f : X ⟶ Y) (n : ℕ) (p) : (smallModArrow f n).app p = .id _ := rfl

lemma smallModArrow_id (X : PairScheme) (n : ℕ) :
    smallModArrow (𝟙 X) n = AbSh.Arrow.id _ :=
  AbSh.Arrow.ext (map_id X) (fun _ => .refl _)

lemma smallModArrow_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    smallModArrow (f ≫ g) n = (smallModArrow f n).comp (smallModArrow g n) :=
  AbSh.Arrow.ext (map_comp f g) (fun _ => .refl _)

/-- The small mod n coefficient system. -/
abbrev smallModCoeffs (n : ℕ) : Coeffs valSites where
  obj X := (smallMod X n).toAbSh.single 0
  move f := ((smallModArrow f n).single 0).hom
  move_id i := congrArg (AbSh.Arrow.single 0) (smallModArrow_id i n)
  move_comp f g := congrArg (AbSh.Arrow.single 0) (smallModArrow_comp f g n)

lemma smallModCoeffs_map (f : X ⟶ Y) (n : ℕ) :
    (smallModCoeffs n).map f = (smallModArrow f n).single 0 := rfl

lemma smallModCoeffs_app (f : X ⟶ Y) (n : ℕ) (p) :
    ((smallModCoeffs n).map f).app p = .id _ := rfl

variable {B : Type} [CommRing B]

/-- The constant map used in the comparison, as a ring sheaf map. -/
def smallModConst (u : X.right ⟶ Sp B) (n : ℕ) :
    (RingSh.const (ValSite X) (B ⧸ Ideal.span {(n : B)})).Hom (smallMod X n) where
  stalk p := (smallConst u).mapModNat n p
  good := (Sheets.map_const _ (Ideal.Quotient.mk _)).of_surjective
    (fun _ => Ideal.Quotient.mk_surjective)
    (((small X).mkMod n).good.comp (smallConst u).good)

lemma smallModConst_mk (u : X.right ⟶ Sp B) (n : ℕ) (p) (b : B) :
    smallModConst u n p (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (smallConst u p b) :=
  rfl

/-- The map of the primitive comparison, as an arrow of abelian sheaves. -/
@[implicit_reducible]
def modCompare (u : X.right ⟶ Sp B) (n : ℕ) :
    (AbSh.const (EtSite X.left) (B ⧸ Ideal.span {(n : B)})).Arrow
      (smallMod X n).toAbSh where
  base := left X
  app p := (smallModConst u n p).toAddMonoidHom
  map := by
    change ((left X).pullSheets (Sheets.const ..)).Map _ _
    rw [Geom.pull_const]
    exact (smallModConst u n).good

lemma modCompare_base (u : X.right ⟶ Sp B) (n : ℕ) :
    (modCompare u n).base = left X := rfl

lemma modCompare_app (u : X.right ⟶ Sp B) (n : ℕ) (p) :
    (modCompare u n).app p = (smallModConst u n p).toAddMonoidHom := rfl

/-- The map of the primitive comparison, as an arrow of sheaf complexes. -/
@[implicit_reducible]
def modCompareCx (u : X.right ⟶ Sp B) (n : ℕ) :
    (CxSh.const (EtSite X.left) (Cx.single 0 (B ⧸ Ideal.span {(n : B)}))).Arrow
      ((smallModCoeffs n).obj X) :=
  (modCompare u n).constSingle 0

lemma modCompareCx_base (u : X.right ⟶ Sp B) (n : ℕ) :
    (modCompareCx u n).base = left X := rfl

lemma modCompareCx_app (u : X.right ⟶ Sp B) (n : ℕ) (p) :
    (modCompareCx u n).app p = Cx.single.map 0 ((modCompare u n).app p) := rfl

lemma natural_smallModConst (f : X ⟶ Y)
    {u : X.right ⟶ Sp B} {u' : Y.right ⟶ Sp B}
    (w : f.right ≫ u' = u) (n : ℕ) (p : ValPoint X) :
    smallModConst u' n (p.push f) = smallModConst u n p := by
  apply RingHom.ext
  intro b
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact congrArg (Ideal.Quotient.mk _) (natural_smallConst f u u' (.id _)
    (by rw [Sp.map_id, Category.comp_id, w]) p b)

lemma natural_modCompare (f : X ⟶ Y)
    {u : X.right ⟶ Sp B} {u' : Y.right ⟶ Sp B}
    (w : f.right ≫ u' = u) (n : ℕ) :
    (smallModArrow f n).comp (modCompare u' n) =
      (modCompare u n).comp (.const (EtSite.map f.left) (.id _)) :=
  AbSh.Arrow.ext (natural_left f).symm fun p =>
    heq_of_eq (congrArg RingHom.toAddMonoidHom (natural_smallModConst f w n p))

lemma natural_modCompareCx (f : X ⟶ Y)
    {u : X.right ⟶ Sp B} {u' : Y.right ⟶ Sp B}
    (w : f.right ≫ u' = u) (n : ℕ) :
    ((smallModCoeffs n).map f).comp (modCompareCx u' n) =
      (modCompareCx u n).comp (.const (EtSite.map f.left) (.id _)) :=
  congrArg (AbSh.Arrow.constSingle 0) (natural_modCompare f w n)

end ValSite

open ValSite

/-- Primitive comparison for algebraic valuation sites. Over an
algebraically closed field of characteristic zero with an arbitrary
valuation ring B. Allow **any** separated finite type generic input
and **any** proper integral-side input, so long as we have a square s.
Coefficients modulo any positive natural number. -/
class PrimitiveComparison : Prop where
  qiso {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {B : ValuationSubring K} {X : PairScheme}
    (s : X ⟶ valBase B)
    [IsSFT s.left] [IsProper s.right]
    (n : ℕ) (hn : n ≠ 0) :
    (modCompareCx (B := B) s.right n).rg.Qiso

end OAI.NumberTheory.Transcendence.Deep
