module

public import OAI.NumberTheory.Transcendence.Deep.Et.Detect
public import OAI.NumberTheory.Transcendence.Deep.Et.Square
public import OAI.NumberTheory.Transcendence.Geo.Topos.Cohomology
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Primitive
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
public import OAI.NumberTheory.Transcendence.Torsion.Tate
public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath

/-!
# The étale higher direct images behind `Records`

The Probe (P2 Relative Primitive) packages the étale realization of
a relative cohomology through a Sweep, including the arithmetic
paths. This file specifies that this is an actual higher direct
image realization in its intended curve application — for **any**
witness of the conditions in `Records`.

There are two comparisons to watch:

* comparison of higher direct image stalk with étale cohomology
  of the fiber (`edge`);
* Betti–étale comparison at a fiber (already built into the
  `Scale.Conjugates` matrices).

See `Expected` for the full claim.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open AlgebraicGeometry CategoryTheory
open Groups Arch Curves Matrix MumfordTate Cell Function Site

variable {S : Scheme.{0}} (X : SFT S)

abbrev derived (m : ℕ) :=
  (EtSite.map X.π).Rpush (Et.coeff (ZMod m) X.X)

abbrev stalk (m : ℕ) (i : ℤ) (x : S.GeomPt) :=
  ((derived X m).stalk x).H i

abbrev sheaf (m : ℕ) (i : ℤ) : Sheets (S := EtSite S) (fun x => stalk X m i x) :=
  ((derived X m).H i).sheets

abbrev fiber (x : S.pt ℂ) := X.baseChange x.hom
abbrev complex : (Sp ℂ).GeomPt := toGeomPt ⟨𝟙 _⟩

lemma complex_map (x : S.pt ℂ) :
    EtSite.map x.hom complex = toGeomPt x :=
  congrArg (OverPoint.mk _) (Category.id_comp _)

abbrev bcRaw (m : ℕ) (x : S.pt ℂ) :
    ((derived X m).stalk (toGeomPt x)) ⟶ₖ ((derived (fiber X x) m).stalk complex) :=
  ((CxSh.Arrow.const _ (.id _)).Rpush _ _ _
    (EtSite.cart (X.cart x.hom).pb)).appAt (complex_map x)

def complexSections (Y : SFT (Sp ℂ)) (m : ℕ) (i : ℤ) :
    Et.cohom (ZMod m) Y.X i ≃+ stalk Y m i complex :=
  .ofBijective (((EtSite.map Y.π).toStalk (Et.coeff (ZMod m) _) complex).H i)
    (Geom.toStalk_qiso _ _ (isStrictCenter_field _).etCenter i)

/-- Base change: stalk to cohomology on the fiber. -/
def edge (m : ℕ) (i : ℤ) (x : S.pt ℂ) :
    stalk X m i (toGeomPt x) →+ Et.cohom (ZMod m) (fiber X x).X i :=
  (complexSections (fiber X x) m i).symm.toAddMonoidHom.comp ((bcRaw X m x).H i)

/-- Same, for the Cell library (canonical identification). -/
def edgeCell (m : ℕ) (i : ℤ) (x : S.pt ℂ) :
    stalk X m i (toGeomPt x) →+ (single (fiber X x)).Het (ZMod m) i :=
  (singleEX (SFT.forget _) (ZMod m) i (fiber X x)).symm.toAddMonoidHom.comp (edge X m i x)

structure Returns (X : SFT S) : Prop where
  lisse (m : ℕ) [NeZero m] (i : ℤ) : (sheaf X m i).Lisse
  edge_iso (m : ℕ) [NeZero m] (i : ℤ) (x : S.pt ℂ) : Bijective (edge X m i x)
  edge_nat {m m'} (i) (x) (v) (a : ZMod m →+ ZMod m') :
    (Et.post _ a).H i (edge X m i x v) =
      edge X m' i x
        ((((Et.coeffPost _ a).Rpush (EtSite.map X.π)).app _).H i v)

variable {A : Type} [CommRing A] [Algebra ℚ A]

abbrev omega : (EtSite (Sp ℚ)).pt := ⟨⟨qbar⟩, Sp.map (algebraMap ℚ qbar)⟩
abbrev prime : Sp A ⟶ Sp ℚ := Sp.map (algebraMap ℚ A)

abbrev enter (x : Pt A) :
    EtEmbedding omega (EtSite.map prime (toGeomPt x)) :=
  .rat (algebraMap qbar ℂ)

/-- Wire paid out over Spec ℚ, giving a Galois element. -/
def arithmetic {x y : Pt A} (w : Wire x y) : GQ :=
  EtEmbedding.fundamental omega (((enter x).path.trans
    ((EtSite.map prime).sendPath w)).trans (enter y).path.symm)

def spin (p : Nat.Primes) {x y : Pt A} (w : Wire x y) : ℚ_[p] :=
  Arith.Local.cycQ p (arithmetic w)

variable {n : Type} [DecidableEq n] [Fintype n]
variable {Y : SchFT A} {d : ℤ}

lemma complex_pt (x : S.pt ℂ) :
    x.hom.pt (Sp.pt (RingHom.id ℂ)) = x :=
  Scheme.pt.ext (show Sp.map _ ≫ x.hom = _ by rw [Sp.map_id, Category.id_comp])

abbrev marks (s : Scale n (single Y) d) (p : Nat.Primes) (x : Pt A) :
    n → (single (fiber Y x)).ET p d :=
  (Along.singleCart (Y.cart x.hom)).etLift p d (complex_pt x) ∘ s.b x

/-- `H` as in `Records` returns the corresponding étale higher direct
image representation, expressed in the lifts of the scale markings.
Namely, reading the dual matrix and undoing the Tate twist gives
the matrix of the rationalization of the limit of the tower transports.
The first clause with `edgeCell` and `w.tr` says that the tower transports
are the ordinary étale transports (identified by the edge isomorphism). -/
structure Reports (r : Returns Y) (H : System A n) (s : Scale n (single Y) d)
    (t : ℤ) : Prop where
  basis (p : Nat.Primes) (x : Pt A) :
    ∃ b : Module.Basis n ℚ_[p] _, (b : n → _) = marks s p x
  matrix {x y : Pt A} (w : Wire x y) (p : Nat.Primes) :
    ∃ f : Deep.ATower.Hom ((single (fiber Y x)).etTower p d)
      ((single (fiber Y y)).etTower p d),
      (∀ j v, f.f j (edgeCell Y ((p : ℕ)^j) d x v) =
        edgeCell Y _ d y (w.tr (r.lisse ((p : ℕ)^j) d) v)) ∧
      Expresses (spin p w ^ (-t) •
        (glDual (H.sweep w)).val.map (ZHat.localMap p))
        (f.rat ∘ marks s p x) (marks s p y)

def ExpectedOver (A : Type) [CommRing A] [Algebra ℚ A] : Prop :=
  ∀ (Y : SchFT A), Solid (single Y) →
    ∃ r : Returns Y,
      ∀ {n : Type} [DecidableEq n] [Fintype n]
        (H : System A n) (d t : ℤ) (s : Scale n (single Y) d),
        (∀ {x y} (p : πpath x y), s.Transports p (glDual (H.tr p))) →
        (∀ {σ x y} (h : Changes σ x y), s.Conjugates t h (glDual (H.sweep h.wire))) →
        Reports r H s t

/-- Applies to any `Records` in the curve setup, in particular to
the line and point of `Primitive`, with number field or `qbar` constants. -/
structure Expected : Prop where
  curve (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (A : Type) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.Smooth K A] [Ring.DimensionLEOne A] [Algebra ℚ A] :
    ExpectedOver A
  point (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    ExpectedOver K
  line (K : Type) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (f : Polynomial K) (hf : f ≠ 0) :
    ExpectedOver (GaussManin.Loc f)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
