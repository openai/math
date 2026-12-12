module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Families of invertible matrices. Common format:
a representation recorded on an indexing set of elements; the
appropriate condition of being a representation is stated separately. -/
abbrev Fam (I n : Type) [DecidableEq n] [Fintype n] := I → GL n ℂ

variable {I : Type}

namespace Fam

variable (U : Fam I n) (V : Fam I m)

def sum : Fam I (n ⊕ m) := fun i ↦ glSum (U i, V i)

def tens : Fam I (n × m) := fun i ↦ glTens (U i, V i)

def dual : Fam I n := fun i ↦ glDual (U i)

def Inter (f : Matrix m n ℂ) : Prop :=
  ∀ i, f * (U i).val = (V i).val * f

def Stable (S : Submodule ℂ (n → ℂ)) : Prop :=
  ∀ i, MatStable (U i).val S

def hull : Subgroup (GL n ℂ) :=
  zSubgroupClosure (Set.range U)

variable (k)

/-- Morphism. -/
structure IsHom (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint k f
  inter : U.Inter V f

def Iso : Prop :=
  ∃ f : Matrix m n ℂ, U.IsHom k V f ∧ Bijective f.mulVec

/-- Direct summand. -/
def SplitIn : Prop :=
  ∃ (i : Matrix m n ℂ) (p : Matrix n m ℂ),
    U.IsHom k V i ∧ V.IsHom k U p ∧ p * i = 1

/-- Subrepresentation: a subspace over k (viewed as a complex
subspace defined over k), stable. -/
structure Subrep (S : Submodule ℂ (n → ℂ)) : Prop where
  rat : DefinedOver k (S : Set (n → ℂ))
  stable : U.Stable S

/-- Simple step in a filtration. -/
structure Step (S T : Submodule ℂ (n → ℂ)) : Prop where
  left : U.Subrep k S
  right : U.Subrep k T
  lt : S < T
  cov : ∀ Z, U.Subrep k Z → S < Z → Z < T → False

/-- Length `d` composition series; only values up to `d` matter. -/
structure Series (d : ℕ) (S : ℕ → Submodule ℂ (n → ℂ)) : Prop where
  first : S 0 = ⊥
  last : S d = ⊤
  step : ∀ i, i < d → U.Step k (S i) (S (i+1))

def Simple : Prop :=
  U.Step k ⊥ ⊤

/-- Every subrepresentation has an invariant complement. -/
def Semisimple : Prop :=
  ∀ S, U.Subrep k S → ∃ T, U.Subrep k T ∧ IsCompl S T

end Fam

/-- Identification of local algebraic closure with ℂ. -/
abbrev Idn (p : Nat.Primes) := PadicAlgCl p ≃+* ℂ

variable {p : Nat.Primes}

def Idn.emb (j : Idn p) : ℚ_[p] →+* ℂ :=
  j.toRingHom.comp (algebraMap ℚ_[p] (PadicAlgCl p))

/-- The coefficient embedding. -/
def Idn.coeff (j : Idn p) (k : IntermediateField ℚ ℂ) : k →+* PadicAlgCl p :=
  j.symm.toRingHom.comp (algebraMap k ℂ)

/-- Continuous representation of the Galois group over the local
coefficient field. -/
def ContinuousRep (j : Idn p) (r : Fam (GK K) n) : Prop :=
  r 1 = 1 ∧ (∀ g h, r (g * h) = r g * r h) ∧
    Continuous (fun g => GeneralLinearGroup.map j.symm.toRingHom (r g))

inductive Tag (K : IntermediateField ℚ ℂ)
  | hod (x : ℂˣ × ℂˣ)
  | gal {p : Nat.Primes} (j : Idn p) (g : GK K)

/-- Local realization (restriction along the Galois homomorphism). -/
def Fam.realize (U : Fam (Tag K) n) (j : Idn p) : Fam (GK K) n :=
  fun g ↦ U (.gal j g)

/-- Elements of stage groups. -/
def tags (X : Sys K n) : Fam (Tag K) n
  | .hod x => X.T (.hod x)
  | .gal (p := p) j g => GeneralLinearGroup.map j.emb (X.rhoAdic p g)

/-- Element version of `tags` (fallback 1 not used on actual stages). -/
def tagPt (X : Sys K n) (i : Tag K) : X.group :=
  open scoped Classical in
  if h : tags X i ∈ X.group then ⟨tags X i, h⟩ else 1

/-- Code for a representation presented on a stage. -/
def code (X : Sys K n) (f : X.group →* GL m ℂ) : Fam (Tag K) m :=
  fun i ↦ f (tagPt X i)

/-- A presentation on the stage `X`, over k. Algebraic representation
defined over k, inducing exactly the given tags. -/
structure Presents (k : IntermediateField ℚ ℂ)
    (X : Sys K n) (U : Fam (Tag K) m) (f : X.group →* GL m ℂ) : Prop where
  reg : Regular f
  rat : RationalOn k f
  eq : code X f = U

/-- Predicates on systems over K. -/
abbrev Pred (K : IntermediateField ℚ ℂ) := RSys.Pred K (RI K)

/-- A representation of the pro-group over k. -/
def Obj (geo : Pred K) (k : IntermediateField ℚ ℂ) (U : Fam (Tag K) m) : Prop :=
  ∃ (n : FI) (X : Sys K n), geo X ∧ ∃ f, Presents k X U f

/-- Stage projection. -/
structure Projection (X : Sys K n) (Y : Sys K m) (q : X.group →* Y.group) : Prop where
  reg : Regular q
  rat : RationalOn ℚ (Y.group.subtype.comp q)
  map (i) : q (tagPt X i) = tagPt Y i

/-- Representations of geometric origin: tensor closure of the
Galois representations of the generators (pair cohomology, Tate).
Last two rules: subrepresentations and quotients; include isomorphic
copies. In particular morphisms just all intertwiners.
Continuity and group law are automatic. -/
inductive Origin (gen : Pred K) (j : Idn p) :
    ∀ {n : Type} [DecidableEq n] [Fintype n], Fam (GK K) n → Prop
  | of {n : Type} [DecidableEq n] [Fintype n]
      {X : Sys K n} : gen X → Origin gen j ((tags X).realize j)
  | unit : Origin gen j (fun _ ↦ (1 : GL Unit ℂ))
  | sum {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {r : Fam (GK K) n} {s : Fam (GK K) m} :
      Origin gen j r → Origin gen j s → Origin gen j (r.sum s)
  | tens {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {r : Fam (GK K) n} {s : Fam (GK K) m} :
      Origin gen j r → Origin gen j s → Origin gen j (r.tens s)
  | dual {n : Type} [DecidableEq n] [Fintype n] {r : Fam (GK K) n} :
      Origin gen j r → Origin gen j r.dual
  | sub {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {r : Fam (GK K) n} {s : Fam (GK K) m} {i : Matrix n m ℂ} :
      Origin gen j r → s.Inter r i → Injective i.mulVec → Origin gen j s
  | quot {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {r : Fam (GK K) n} {s : Fam (GK K) m} {q : Matrix m n ℂ} :
      Origin gen j r → r.Inter s q → Surjective q.mulVec → Origin gen j s

/-! ## Adequacy claims -/

def IdnSupply : Prop :=
  ∀ {p : Nat.Primes} (k : IntermediateField ℚ ℂ), k ≤ qbar → ∀ l : k →+* PadicAlgCl p.val,
    ∃ j : Idn p, j.coeff k = l

/-- Inverse system and codes at one stage. -/
structure StageAdequacy (geo : Pred K) (X : Sys K n) : Prop where
  tagPt_eq (i) : (tagPt X i).val = tags X i
  dense {p : Nat.Primes} (j : Idn p) :
    zClosure (Set.range ((tags X).realize j)) = X.group
  -- Inverse system
  reorder {m : FI} {Y : Sys K m} (hY : geo Y) :
    Y.GeneratedBy X ↔ ∃ q, Projection X Y q
  identity : Projection X X (.id _)
  compose {m l : FI} {Y : Sys K m} {Z : Sys K l} {q r} :
    Projection X Y q → Projection Y Z r → Projection X Z (r.comp q)
  unique {m : FI} {Y : Sys K m} {q r} :
    Projection X Y q → Projection X Y r → q = r
  surjective {m : FI} {Y : Sys K m} {q} :
    geo Y → Projection X Y q → Surjective q
  -- Codes identify Hom (as pro-group to GL).
  inj {m : FI} {f g : X.group →* GL m ℂ} :
    Regular f → Regular g → code X f = code X g → f = g
  pull {m l : FI} {Y : Sys K m} {U : Fam (Tag K) l} {k : _} {q f} :
    Projection X Y q → Presents k Y U f → Presents k X U (f.comp q)
  -- Codes detect conditions on elements, e.g., stable subspaces.
  range_closed {m : FI} {f : X.group →* GL m ℂ} (h : Regular f) :
    zClosure (Set.range (code X f)) = Set.range f
  stable {m : FI} {f : X.group →* GL m ℂ} (h : Regular f) (S) :
    (code X f).Stable S ↔ ∀ g, MatStable (f g).val S
  morphism {m l : FI} {f : X.group →* GL m ℂ} {g : X.group →* GL l ℂ}
      (hf : Regular f) (hg : Regular g) (a : Matrix l m ℂ) :
    (code X f).Inter (code X g) a ↔ ∀ x, a * (f x).val = (g x).val * a

/-- Tag encoding works on the entire directed system. -/
structure ProAdequacy (geo : Pred K) : Prop where
  nonempty : ∃ (n : FI) (X : Sys K n), geo X
  stage {n : FI} {X : Sys K n} : geo X → StageAdequacy geo X
  upper {n m : FI} {X : Sys K n} {Y : Sys K m} (hx : geo X) (hy : geo Y) :
    geo (X.sum Y) ∧ X.GeneratedBy (X.sum Y) ∧ Y.GeneratedBy (X.sum Y)

/-- Recover the rational category. -/
structure RationalAdequacy (geo : Pred K) : Prop where
  objs {n : FI} (U : Fam (Tag K) n) :
    Obj geo ⊥ U ↔ ∃ X : Sys K n, geo X ∧ tags X = U
  morphism {n m : FI} {X : Sys K n} {Y : Sys K m} (hx : geo X) (hy : geo Y)
      (f : Matrix m n ℂ) :
    (tags X).IsHom ⊥ (tags Y) f ↔ X.IsHom Y f
  unit : tags (RSys.unit K (RI K)) = (fun _ ↦ 1)
  sum {n m : FI} {X : Sys K n} {Y : Sys K m} (hx : geo X) (hy : geo Y) :
    tags (X.sum Y) = (tags X).sum (tags Y)
  tens {n m : FI} {X : Sys K n} {Y : Sys K m} (hx : geo X) (hy : geo Y) :
    tags (X.tens Y) = (tags X).tens (tags Y)
  dual {n : FI} {X : Sys K n} (hx : geo X) :
    tags X.dual = (tags X).dual
  closed : geo.TensorClosed

/-- Local realizations: restriction gives a fully faithful embedding,
image exactly the representations of geometric origin. -/
structure LocalAdequacy (geo gen : Pred K) (j : Idn p) : Prop where
  rep {n : FI} (r : Fam (GK K) n) : Origin gen j r → ContinuousRep j r
  equivalence {n : FI} (r : Fam (GK K) n) :
    Origin gen j r ↔ ∃ U, Obj geo ⊤ U ∧ U.realize j = r
  injective {n : FI} {U V : Fam (Tag K) n}
      (h : Obj geo ⊤ U) (h' : Obj geo ⊤ V) : U.realize j = V.realize j → U = V
  morphism {n m : FI} {U : Fam (Tag K) n} {V : Fam (Tag K) m}
      (h : Obj geo ⊤ U) (h' : Obj geo ⊤ V) (f : Matrix m n ℂ) :
    (U.realize j).Inter (V.realize j) f ↔ U.Inter V f
  compatible {k : _} {n : FI} {U : Fam (Tag K) n} (h : Obj geo k U)
      (j' : Idn p) (hj : j.coeff k = j'.coeff k) (g) :
    GeneralLinearGroup.map j.symm.toRingHom (U.realize j g) =
      GeneralLinearGroup.map j'.symm.toRingHom (U.realize j' g)

structure Adequacy (geo gen : Pred K) : Prop where
  supply : IdnSupply
  exists_idn (p : Nat.Primes) : Nonempty (Idn p)
  generates : gen.Generate = geo
  pro : ProAdequacy geo
  rational : RationalAdequacy geo
  localAd {p : Nat.Primes} (j : Idn p) : LocalAdequacy geo gen j

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
