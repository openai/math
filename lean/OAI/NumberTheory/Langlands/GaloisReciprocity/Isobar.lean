module

public import OAI.NumberTheory.Langlands.Params
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Ops
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.FinMatch

/-!
# Unitary isobar attached to a homogeneous representation

Target/formal API for the homogeneous normalized variant of reciprocity.
In particular it gives the P8 assertions all finite, infinity angles/signs,
and every-good Satake descent. Additionally includes a weaker conclusion
without semisimplicity. Assumes the indicated period rings and local WD in
the definitions; the goal is to discharge for the canonical choices.

See also the simple, unnormalized bijection (P8 introduction).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Langlands

open _root_.NumberField Filter Langlands.GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X : FRep (QpBar p) (AbsGal F)} {w : ℤ} {I : Isobar F}

variable (ι X w)

/-- Normalized geometric Frobenius eigenvalues, for use at good places. -/
def normalizedRoots (v : FinPlace F) : Multiset ℂ :=
  (X.gFrobRoots v).map fun x => (v.q : ℂ)^(-(w : ℂ)/2) * ι x

/-- Almost everywhere Satake criterion. -/
def IsobarMatch (I : Isobar F) : Prop :=
  ∀ᶠ v in cofinite, I.satake v = normalizedRoots ι X w v

variable [PeriodRings] [LocalWDData]

/-- Normalized local Weil–Deligne pair (not semisimplified). -/
def normalizedWD (v : FinPlace F) : WD ℂ (LocalWeil v.Comp) :=
  ((X.wd v).map ι.toRingHom).twist ((w : ℂ)/2)

/-- All places assertions for a normalized match. -/
structure IsobarSpec (I : Isobar F) : Prop where
  rank : I.rank = X.dim
  cuspidal : I.Cuspidal ↔ X.Simple
  good {v} : X.Good v → I.Unramified v ∧ I.satake v = normalizedRoots ι X w v
  unitary_finite (v) : (I.params.finite v).Unitary
  unitary_infinite (v) : (I.params.infinite v).Unitary
  toParam (v) : (normalizedWD ι X w v).toParam = I.params.finite v
  actual : X.Semisimple → ∀ v, (normalizedWD ι X w v).cl = (I.params.finite v).wd
  angles (τ) : archWeightsOf I.params.infinite (ι.toRingHom.comp τ) =
    (X.ht τ).map fun a => (w+2*a, 0)
  signs (v : InfinitePlace F) : v.IsReal →
    ι (X.char (v.loc.galMap (AbsGal.archConj v.Comp))) =
      Complex.I ^ w * jTraceOf I.params.infinite v

variable {ι X w}

/-- Normalized isobar reciprocity assertion; forward direction. -/
class IsobarReciprocity : Prop where
  result : ∀ {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal F)} {w : ℤ},
    X.Geometric → X.HasWeight ι w →
    (∃! I, IsobarMatch ι X w I) ∧
    (∀ I, IsobarMatch ι X w I → IsobarSpec ι X w I)

lemma IsobarMatch.spec [IsobarReciprocity] (hI : IsobarMatch ι X w I)
    (hg : X.Geometric) (hw : X.HasWeight ι w) :
    IsobarSpec ι X w I :=
  (IsobarReciprocity.result hg hw).2 _ hI

lemma IsobarMatch.unique [IsobarReciprocity] (hI : IsobarMatch ι X w I)
    {J : Isobar F} (hJ : IsobarMatch ι X w J)
    (hg : X.Geometric) (hw : X.HasWeight ι w) : I = J :=
  (IsobarReciprocity.result hg hw).1.unique hI hJ

/-- Simple case: normalized Satake existence and uniqueness,
with match even at every good place. -/
lemma IsobarReciprocity.cusp [IsobarReciprocity]
    {n : ℕ} [NeZero n] (hd : X.dim = n) (hs : X.Simple)
    (hg : X.Geometric) (hw : X.HasWeight ι w) :
    ∃ π : UCusp F n,
      (∀ᶠ v in cofinite, π.satake v = normalizedRoots ι X w v) ∧
      (∀ v, X.Good v → (π.loc v).Spherical ∧ π.satake v = normalizedRoots ι X w v) ∧
      ∀ τ : UCusp F n, (∀ᶠ v in cofinite, τ.satake v = normalizedRoots ι X w v) → τ = π := by
  obtain ⟨I, hI⟩ := (IsobarReciprocity.result hg hw).1.exists
  have h := hI.spec hg hw
  obtain ⟨π, rfl⟩ := (I.cuspidal_iff_of (h.rank.trans hd)).mp (h.cuspidal.mpr hs)
  refine ⟨π, by simpa [IsobarMatch] using hI, fun v hv => ?_, fun τ hτ => ?_⟩
  · simpa using h.good hv
  · have : IsobarMatch ι X w (Isobar.of τ) := by simpa [IsobarMatch]
    exact (Isobar.of_inj _ _).mp (this.unique hI hg hw)

end OAI.NumberTheory.Langlands.GaloisReciprocity
