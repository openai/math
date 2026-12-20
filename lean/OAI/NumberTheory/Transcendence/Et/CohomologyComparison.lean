module

public import OAI.NumberTheory.Transcendence.Et.SmallEtaleTopology
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt


@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.EtID

open AlgebraicGeometry CategoryTheory Limits Abelian

abbrev Ab (X : Scheme.{0}) :=
  Sheaf X.smallEtaleTopology AddCommGrpCat.{1}

abbrev const (X : Scheme.{0}) : AddCommGrpCat.{1} ⥤ Ab X :=
  constantSheaf _ _

variable {X Y : Scheme.{0}}

scoped instance : IsGrothendieckAbelian.{1} (Ab X) := by
  have : EssentiallySmall.{1} X.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

scoped instance : HasExt.{1} (Ab X) := inferInstance

abbrev H (A : Ab X) (n : ℕ) : Type 1 :=
  Sheaf.H A n

section Pull
variable (f : X ⟶ Y)

abbrev adj : pullAb f ⊣ pushAb f :=
  (baseChange f).sheafAdjunctionContinuous _ _ _

open scoped ToposInterop in
scoped instance : PreservesFiniteLimits (pullAb f) := by
  let e := equivAb Y
  exact preservesFiniteLimits_of_natIso
    (Functor.isoWhiskerLeft e.inverse (equivAb_pullIso f).symm ≪≫
      (Functor.associator ..).symm ≪≫
      Functor.isoWhiskerRight e.counitIso _ ≪≫ Functor.leftUnitor _)

scoped instance : PreservesFiniteColimits (pullAb f) :=
  have : PreservesColimitsOfSize.{0,0} (pullAb f) := (adj f).leftAdjoint_preservesColimits
  by infer_instance

scoped instance : (pullAb f).Additive :=
  Functor.additive_of_preserves_binary_products _

end Pull

abbrev small (R : Type) [AddCommGroup R] : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (ULift R)

abbrev smallMap {R S : Type} [AddCommGroup R] [AddCommGroup S] (g : R →+ S) :
    small R ⟶ small S :=
  AddCommGrpCat.uliftFunctor.map (AddCommGrpCat.ofHom g)

def generator (X : Scheme.{0}) (M : AddCommGrpCat.{1}) (U : X.Etaleᵒᵖ) :
    M ⟶ ((const X).obj M).obj.obj U :=
  (toSheafify X.smallEtaleTopology ((Functor.const _).obj M)).app U

/-- The canonical identification of pullback on constants.
Normalization just says that the adjoint sends constant sections to
constant sections with the same value (a specification on generators). -/
structure PullConstant (f : X ⟶ Y) where
  iso (M : AddCommGrpCat.{1}) :
    (pullAb f).obj ((const Y).obj M) ≅ (const X).obj M
  normalized (M : AddCommGrpCat.{1}) (U : Y.Etaleᵒᵖ) :
    generator Y M U ≫ ((adj f).homEquiv _ _ (iso M).hom).hom.app U =
      generator X M ((baseChange f).op.obj U)

/-- Pullback on cohomology, on any sheaves equipped with a comparison
over the scheme morphism. -/
def pullH {f : X ⟶ Y} (c : PullConstant f)
    {A : Ab Y} {B : Ab X} (g : (pullAb f).obj A ⟶ B)
    (n : ℕ) (x : H A n) : H B n :=
  (Ext.mk₀ (c.iso (small ℤ)).inv).comp
    ((x.mapExactFunctor (pullAb f)).comp (Ext.mk₀ g) (add_zero n)) (zero_add n)

/-! ## The identification for constant coefficients

An arbitrary (small) coefficient ring is enough for the applications.
Its multiplication doesn't play a role here. Functoriality is for
arbitrary additive maps (so also recovers the usual module structures,
by naturality in multiplication by scalars).
-/

/-- Allow another representative for the constant sheaf. This lets
us identify long exact sequences with less transport of data. -/
structure Representatives where
  c {X Y : Scheme.{0}} (f : X ⟶ Y) : PullConstant f
  C (X : Scheme.{0}) (R : Type) [Ring R] : Ab X
  iso (X : Scheme.{0}) (R : Type) [Ring R] :
    (const X).obj (small R) ≅ C X R

variable {R S : Type} [Ring R] [Ring S]

namespace Representatives
variable (s : Representatives)

def mapC (X : Scheme.{0}) (a : R →+ S) : s.C X R ⟶ s.C X S :=
  (s.iso X R).inv ≫ (const X).map (smallMap a) ≫ (s.iso X S).hom

def pullC (R : Type) [Ring R] (f : X ⟶ Y) :
    (pullAb f).obj (s.C Y R) ⟶ s.C X R :=
  (pullAb f).map (s.iso Y R).inv ≫ ((s.c f).iso (small R)).hom ≫ (s.iso X R).hom

def constantClass (X : Scheme.{0}) (r : R) : H (s.C X R) 0 :=
  Ext.mk₀ ((const X).map (smallMap (zmultiplesHom R r)) ≫ (s.iso X R).hom)
end Representatives

/-- Absolute identification: schemes. -/
structure Absolute (s : Representatives) where
  iso (X : Scheme.{0}) (R : Type) [Ring R] (n : ℕ) :
    Et.cohom R X n ≃+ H (s.C X R) n
  constant (X : Scheme.{0}) {R : Type} [Ring R] (r : R) :
    iso X R 0 (Et.constClass X r) = s.constantClass X r
  post (X : Scheme.{0}) {R S : Type} [Ring R] [Ring S] (a : R →+ S) (n : ℕ) (x) :
    iso X S n ((Et.post X a).H n x) =
      Sheaf.H.map (s.mapC X a) n (iso X R n x)
  pull {X Y : Scheme.{0}} (f : X ⟶ Y) (R : Type) [Ring R] (n : ℕ) (x) :
    iso X R n ((Et.pull R f).H n x) =
      pullH (s.c f) (s.pullC R f) n (iso Y R n x)

/-! ## Pairs -/

/-- A presentation of the standard short exact sequence computing
relative cohomology. The right member `Q` is identified with the
pushforward along i via the adjoint of `α`; the left member `K`
is the kernel. -/
structure Sequence (s : Representatives) (i : Y ⟶ X) (R : Type) [Ring R] where
  K : Ab X
  Q : Ab X
  ι : K ⟶ s.C X R
  π : s.C X R ⟶ Q
  zero : ι ≫ π = 0
  ses : (ShortComplex.mk ι π zero).ShortExact
  α : (pullAb i).obj Q ⟶ s.C Y R
  restrict : (pullAb i).map π ≫ α = s.pullC R i
  isIso : IsIso ((adj i).homEquiv _ _ α)
  compare (n : ℕ) : Function.Bijective (pullH (s.c i) α n)

variable {s : Representatives}

abbrev rel (i : Y ⟶ X) (R : Type) [Ring R] :=
  Cx.fiber (Et.pull R i)

abbrev relPost (i : Y ⟶ X) (a : R →+ S) :
    rel i R ⟶ₖ rel i S :=
  Cx.fiber.map _ _ (Et.post_pull a i).symm

abbrev relPull {X' Y' : Scheme.{0}} (R : Type) [Ring R]
    {i : Y ⟶ X} {i' : Y' ⟶ X'} (f : X ⟶ X') (g : Y ⟶ Y')
    (w : i ≫ f = g ≫ i') :
    rel i' R ⟶ₖ rel i R :=
  Cx.fiber.map (Et.pull R f) (Et.pull R g)
    (by rw [← Et.pull_comp, ← Et.pull_comp, w])

/-- Identification for a single pair, including maps of long exact sequences.
Boundary on the Mathlib side defined via post-composition with the Ext class.
The last equation uses the identification of cohomology of the pushforward sheaf
already provided in `Sequence.compare`. On our side, `Cx.fiber.δ` has a minus sign
in terms of the underlying cochains of the fiber; this convention agrees
with taking the differential of a lift. -/
structure Relative (s : Representatives) (abs : Absolute s)
    (i : Y ⟶ X) (R : Type) [Ring R] where
  seq : Sequence s i R
  iso (n : ℕ) : (rel i R).H n ≃+ H seq.K n
  forget (n : ℕ) (x) :
    abs.iso X R n ((Cx.fiber.π _).H n x) =
      Sheaf.H.map seq.ι n (iso n x)
  boundary (n : ℕ) (x y)
      (e : abs.iso Y R n x = pullH (s.c i) seq.α n y) :
    iso (n+1) (Cx.fiber.δ _ (Nat.cast_succ n).symm x) =
      y.comp seq.ses.extClass rfl

/-- The full identification including functoriality on pairs.
The maps `t` of kernel sheaves here are characterized by compatibility
with the inclusions. -/
structure Identification where
  s : Representatives
  abs : Absolute s
  pair {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i]
    (R : Type) [Ring R] : Relative s abs i R
  post {X Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i]
      {R S : Type} [Ring R] [Ring S] (a : R →+ S) :
    ∃ t : (pair i R).seq.K ⟶ (pair i S).seq.K,
      t ≫ (pair i S).seq.ι = (pair i R).seq.ι ≫ s.mapC X a ∧
      ∀ (n : ℕ) (x),
        (pair i S).iso n ((relPost i a).H n x) =
          Sheaf.H.map t n ((pair i R).iso n x)
  pull {X Y X' Y' : Scheme.{0}}
      {i : Y ⟶ X} {i' : Y' ⟶ X'} [IsClosedImmersion i] [IsClosedImmersion i']
      (R : Type) [Ring R]
      (f : X ⟶ X') (g : Y ⟶ Y') (w : i ≫ f = g ≫ i') :
    ∃ t : (pullAb f).obj (pair i' R).seq.K ⟶ (pair i R).seq.K,
      t ≫ (pair i R).seq.ι = (pullAb f).map (pair i' R).seq.ι ≫ s.pullC R f ∧
      ∀ (n : ℕ) (x),
        (pair i R).iso n ((relPull R f g w).H n x) = pullH (s.c f) t n ((pair i' R).iso n x)

/-- Identification theorem: there are natural isomorphisms with Mathlib's
sheaf cohomology (and for pairs, with the Mathlib sheaf cohomology of the
relative sheaf). -/
structure MathlibIdentification : Prop where
  exists_id : Nonempty Identification
  negative (X : Scheme.{0}) (R : Type) [Ring R] (i : ℤ) (hi : i < 0) :
    Subsingleton (Et.cohom R X i)
  negative_rel {X Y : Scheme.{0}} (f : Y ⟶ X) (R : Type) [Ring R] (i : ℤ) (hi : i < 0) :
    Subsingleton ((rel f R).H i)

/-! ## Consequences of the specifications -/

lemma pullH_map {f : X ⟶ Y} (c : PullConstant f)
    {A A' : Ab Y} {B : Ab X} (a : A ⟶ A') (g : (pullAb f).obj A' ⟶ B) (n : ℕ) (x : H A n) :
    pullH c g n (Sheaf.H.map a n x) =
      pullH c ((pullAb f).map a ≫ g) n x := by
  rw [pullH, Sheaf.H.map_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc _ _ _ _ (zero_add 0) (by omega),
    Ext.mk₀_comp_mk₀, pullH]

lemma map_pullH {f : X ⟶ Y} (c : PullConstant f)
    {A : Ab Y} {B B' : Ab X} (g : (pullAb f).obj A ⟶ B) (b : B ⟶ B') (n : ℕ) (x : H A n) :
    Sheaf.H.map b n (pullH c g n x) = pullH c (g ≫ b) n x := by
  rw [Sheaf.H.map_apply, pullH, Ext.comp_assoc _ _ _ _ (add_zero n) (by omega),
    Ext.comp_assoc _ _ _ _ (zero_add 0) (by omega), Ext.mk₀_comp_mk₀, pullH]

lemma Sequence.compare_restrict {i : Y ⟶ X}
    (seq : Sequence s i R) (a : Absolute s) (n : ℕ) (x) :
    pullH (s.c i) seq.α n (Sheaf.H.map seq.π n (a.iso X R n x)) =
      a.iso Y R n ((Et.pull R i).H n x) := by
  rw [pullH_map, seq.restrict, a.pull]

lemma generator_ext (M : AddCommGrpCat.{1}) {A : Ab X}
    {a b : (const X).obj M ⟶ A}
    (h : ∀ U, generator X M U ≫ a.hom.app U = generator X M U ≫ b.hom.app U) :
    a = b := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext X.smallEtaleTopology _ _ A.property
  exact NatTrans.ext (funext h)

instance {f : X ⟶ Y} : Subsingleton (PullConstant f) := by
  constructor
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  congr
  funext M
  apply Iso.ext
  exact ((adj f).homEquiv _ _).injective
    (generator_ext M (fun U => (ha M U).trans (hb M U).symm))

end OAI.NumberTheory.Transcendence.EtID
