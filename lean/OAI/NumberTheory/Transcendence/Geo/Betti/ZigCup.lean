module

public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CartesianCross
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellZig
public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup
public import OAI.NumberTheory.Transcendence.Geo.Topos.AssocPairing

/-!
# The singular–Godement comparison and cup products

Sheafify the Alexander–Whitney pairing on test cochains. It receives
the pairing on the constant sheaf; its pairing on global sections
receives the pairing on test cochains. Passing to derived sections
by Godement also respects pairings. Thus we have strict multiplicativity
through both arrows of the comparison zigzag.

Specializing to singular cochains yields compatibility of singular
and sheaf cohomological cup products.
-/

@[expose] public section
noncomputable section

open CategoryTheory TopologicalSpace

namespace OAI.NumberTheory.Transcendence

-- Keep defeq checks from unfolding through the complexes.
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
attribute [local irreducible] CxSh.Pairing.onCochains Cell.coh Cell.cohNat

namespace Betti

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {A' B' C' : Type} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']

namespace SS

lemma cup_augMap (K : SSet.{0}) (p : A →+ B →+ C) :
    (Cx.single.pairing rfl p).Maps (cup K p)
      (augMap A K) (augMap B K) (augMap C K) := by
  intro i j k h a b
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; subst k
      exact (cup_aug_aug p (Cx.single.val a) (Cx.single.val b)).symm
    · let := Cx.single.subsingleton (A := B) hj
      rw [Subsingleton.elim b 0]; simp only [map_zero]
  · let := Cx.single.subsingleton (A := A) hi
    rw [Subsingleton.elim a 0]; simp only [map_zero, AddMonoidHom.zero_apply]

end SS

namespace Test

variable {X Y : Test}

abbrev cup (X : Test) (p : A →+ B →+ C) :
    Cx.Pairing (X.cochain A) (X.cochain B) (X.cochain C) :=
  SS.cup X.K p

lemma cup_pull (p : A →+ B →+ C) (f : X ⟶ Y) :
    (Y.cup p).Maps (X.cup p) (pull A f) (pull B f) (pull C f) :=
  SS.cup_pull p f.app

abbrev cochainsCup (p : A →+ B →+ C) :
    Cx.PairingF (cochains A) (cochains B) (cochains C) :=
  SS.viaCup simplices p

abbrev presheafCup (X : Test) (p : A →+ B →+ C) :
    Cx.PairingF (X.presheaf A) (X.presheaf B) (X.presheaf C) :=
  (cochainsCup p).whisker X.subopens.op

def sheafCup (X : Test) (p : A →+ B →+ C) :
    CxSh.Pairing (X.sheaf A) (X.sheaf B) (X.sheaf C) :=
  (TopSite X).assocPairing (X.presheafCup p)

variable (p : A →+ B →+ C)

lemma cup_germAt {U : Opens X} {x : X} (hx : x ∈ U) :
    ((X.sub U).cup p).Maps ((X.sheafCup p).app x)
      (germAt hx) (germAt hx) (germAt hx) :=
  (TopSite X).assocPairing_maps_germ (X.presheafCup p) ⟨hx⟩

lemma cup_germ (x : X) :
    (X.cup p).Maps ((X.sheafCup p).app x)
      (X.germ x) (X.germ x) (X.germ x) :=
  (cup_germAt p (show x ∈ (⊤ : Opens X) from trivial)).comp (cup_pull p _)

lemma cup_toGlobal :
    (X.cup p).Maps (X.sheafCup p).global
      (X.toGlobal A) (X.toGlobal B) (X.toGlobal C) :=
  fun _ _ _ h a b => CxSh.section_ext fun x _ => cup_germ p x h a b

lemma cup_sheafAug :
    (CxSh.Pairing.const _ (Cx.single.pairing rfl p)).Maps (X.sheafCup p)
      (X.sheafAug A) (X.sheafAug B) (X.sheafAug C) :=
  fun x => (cup_germ p x).comp (SS.cup_augMap _ p)

lemma cup_stalkMap (f : X ⟶ Y) (x : X) :
    ((Y.sheafCup p).app (f.map x)).Maps ((X.sheafCup p).app x)
      (stalkMap A f x) (stalkMap B f x) (stalkMap C f x) := by
  intro i j k h a b
  obtain ⟨_, rfl⟩ := surjective_germ a
  obtain ⟨_, rfl⟩ := surjective_germ b
  rw [← cup_germ p (f.map x), stalkMap_germ_apply, stalkMap_germ_apply,
    stalkMap_germ_apply, cup_pull p f, cup_germ p x]

lemma cup_sheafPost (q : A' →+ B' →+ C') (a : A →+ A') (b : B →+ B') (c : C →+ C')
    (h : ∀ x y, c (p x y) = q (a x) (b y)) :
    (X.sheafCup p).Maps (X.sheafCup q) (X.sheafPost a) (X.sheafPost b) (X.sheafPost c) :=
  (TopSite X).maps_assocPairing (X.presheafCup p) (X.presheafCup q)
    (fun _ => SS.cup_post _ p q a b c h)

/-! ### Through the comparison -/

lemma cup_coeffs (f : X ⟶ Y) :
    (Y.sheafCup p).MapsArrow (X.sheafCup p)
      ((coeffs A).map f) ((coeffs B).map f) ((coeffs C).map f) :=
  ⟨rfl, rfl, cup_stalkMap p f⟩

def middleCup : Cx.PairingF (middle A) (middle B) (middle C) where
  app X := (X.unop.sheafCup p).rg
  naturality f := (cup_coeffs p f.unop).rg

def theoryCup : Cx.PairingF (sheafTheory A) (sheafTheory B) (sheafTheory C) where
  app X := (CxSh.Pairing.const (TopSite X.unop) (Cx.single.pairing rfl p)).rg
  naturality {X Y} f := by
    have h : (CxSh.Pairing.const (TopSite X.unop) (Cx.single.pairing rfl p)).MapsArrow
        (CxSh.Pairing.const _ (Cx.single.pairing rfl p))
        ((constants A).map f.unop) ((constants B).map f.unop) ((constants C).map f.unop) :=
      ⟨rfl, rfl, fun _ _ _ _ _ _ _ => rfl⟩
    exact h.rg

lemma cup_toMiddle :
    (cochainsCup p).Maps (middleCup p) (toMiddle A) (toMiddle B) (toMiddle C) :=
  fun X => (X.unop.sheafCup p).maps_intoRsections.comp (cup_toGlobal p)

lemma cup_constToMiddle :
    (theoryCup p).Maps (middleCup p)
      (constToMiddle A) (constToMiddle B) (constToMiddle C) :=
  fun X => (cup_sheafAug (X := X.unop) p).rg

lemma cup_middlePost (q : A' →+ B' →+ C') (a : A →+ A') (b : B →+ B') (c : C →+ C')
    (h : ∀ x y, c (p x y) = q (a x) (b y)) :
    (middleCup p).Maps (middleCup q) (middlePost a) (middlePost b) (middlePost c) :=
  fun X => (cup_sheafPost (X := X.unop) p q a b c h).rg

end Test

/-! ### Singular specialization -/

abbrev middleCup (p : A →+ B →+ C) :
    Cx.PairingF (middle A) (middle B) (middle C) :=
  (Test.middleCup p).whisker Test.singular.op

abbrev theoryCup (p : A →+ B →+ C) :
    Cx.PairingF (sheafTheory A) (sheafTheory B) (sheafTheory C) :=
  (Test.theoryCup p).whisker Test.singular.op

lemma cup_toMiddle (p : A →+ B →+ C) :
    (viaCup (𝟭 _) p).Maps (middleCup p) (toMiddle A) (toMiddle B) (toMiddle C) :=
  fun X => Test.cup_toMiddle p (Test.singular.op.obj X)

lemma cup_constToMiddle (p : A →+ B →+ C) :
    (theoryCup p).Maps (middleCup p)
      (constToMiddle A) (constToMiddle B) (constToMiddle C) :=
  fun X => Test.cup_constToMiddle p (Test.singular.op.obj X)

section Space

open Opposite

variable {i j k : ℤ}

abbrev sheafPair (X : Type) [TopologicalSpace X] (p : A →+ B →+ C) :=
  (CxSh.Pairing.const (TopSite X) (Cx.single.pairing (zero_add 0) p)).rg

lemma ClassZig.cup
    {X : Type} [TopologicalSpace X]
    {x : cohom A X i} {y : cohom B X j}
    {x' : sheafCohom A X i} {y' : sheafCohom B X j}
    (hx : ClassZig x x') (hy : ClassZig y y')
    (p : A →+ B →+ C) (h : i+j=k) :
    ClassZig ((cup X p).H h x y) ((sheafPair X p).H h x' y') :=
  ((cup_toMiddle p (op (TopCat.of X))).H h x y).trans
    ((congrArg₂ (fun a b => ((middleCup p).app (op (TopCat.of X))).H h a b) hx hy).trans
      ((cup_constToMiddle p (op (TopCat.of X))).H h x' y').symm)

end Space

section Via

variable {J : Type*} [Category* J]

abbrev theoryViaCup (F : J ⥤ TopCat.{0}) (p : A →+ B →+ C) :=
  (theoryCup p).whisker F.op

abbrev middleViaCup (F : J ⥤ TopCat.{0}) (p : A →+ B →+ C) :=
  (middleCup p).whisker F.op

lemma viaCup_toMiddle (F : J ⥤ TopCat.{0}) (p : A →+ B →+ C) :
    (viaCup F p).Maps (middleViaCup F p)
      ((toMiddle A).whisker F.op) ((toMiddle B).whisker F.op) ((toMiddle C).whisker F.op) :=
  fun j => cup_toMiddle p (F.op.obj j)

lemma viaCup_constToMiddle (F : J ⥤ TopCat.{0}) (p : A →+ B →+ C) :
    (theoryViaCup F p).Maps (middleViaCup F p)
      ((constToMiddle A).whisker F.op)
      ((constToMiddle B).whisker F.op)
      ((constToMiddle C).whisker F.op) :=
  fun j => cup_constToMiddle p (F.op.obj j)

end Via

end Betti

/-! ### Cross product on cells -/

namespace Cell
open MonoidalCategory Betti

variable {J : Type*} [Category* J] [CartesianMonoidalCategory J]
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable (F : J ⥤ TopCat.{0}) {X Y : Cell J} {i j k : ℤ}

abbrev pairSh (p : A →+ B →+ C) (h : i+j=k) :
    X.HSh F A i →+ Y.HSh F B j →+ (X ⊗ Y).HSh F C k :=
  ((theoryViaCup F p).cross.cell X Y).H h

abbrev pairZig (p : A →+ B →+ C) (h : i+j=k) :
    X.HZig F A i →+ Y.HZig F B j →+ (X ⊗ Y).HZig F C k :=
  ((middleViaCup F p).cross.cell X Y).H h

lemma zig_cross (p : A →+ B →+ C) (h : i+j=k)
    (x : X.HS F A i) (y : Y.HS F B j) :
    (X ⊗ Y).zig F C k (((viaCup F p).cross.cell X Y).H h x y) =
      pairZig F p h (X.zig F A i x) (Y.zig F B j y) :=
  (viaCup_toMiddle F p).cross.cell.H h x y

lemma zag_cross (p : A →+ B →+ C) (h : i+j=k)
    (x : X.HSh F A i) (y : Y.HSh F B j) :
    (X ⊗ Y).zag F C k (pairSh F p h x y) =
      pairZig F p h (X.zag F A i x) (Y.zag F B j y) :=
  (viaCup_constToMiddle F p).cross.cell.H h x y

variable {F}

/--
Given inputs matching under the comparison zigzag, the cross products
also match. Specialize to multiplication pairing for `crossS`.
-/
lemma Zig.cross
    {x : X.HS F A i} {y : Y.HS F B j}
    {x' : X.HSh F A i} {y' : Y.HSh F B j}
    (hx : Zig x x') (hy : Zig y y')
    (p : A →+ B →+ C) (h : i+j=k) :
    Zig (X := X ⊗ Y) (((viaCup F p).cross.cell X Y).H h x y) (pairSh F p h x' y') := by
  unfold Zig at hx hy ⊢
  rw [zig_cross, zag_cross, hx, hy]

end Cell
end OAI.NumberTheory.Transcendence
