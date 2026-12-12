module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellMore
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSystemSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactActual
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.ProbeSpec

/-!
# Effective measurement theorem

P1 thm:M, effective assertion. We ask to compute even a twist threshold
that works for every larger twist. For the resulting measurements we
compute the Betti data; the normalized lower bounds on radii are 1.

Algorithms as in `One/A`: uses the period input, hence in particular
expression input (including bases for concrete cohomologies of pairs,
and derived constructions and arbitrary geometric subquotients).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open AlgebraicGeometry CategoryTheory Matrix
open Effective Deep Groups Measurement Cell Trellis
local notation "cc" => algebraMap ℚ ℂ

variable (pp : PP) {n m I F : Type}
  [DecidableEq n] [Fintype n] [ERep n]
  [DecidableEq m] [Fintype m] [ERep m]
  [DecidableEq F] [Fintype F] [ERep F]
  [DecidableEq I] [Fintype I] [ERep I]
  {B : L.Base}

/-- Monodromy on any loop (given semialgebraically); also change of
basis for the quotient, reader and writer coefficient data. -/
instance : ERep (Front B n F I) :=
  ⟨fun M => getE M.mon ∧ₑ getE M.basis ∧ₑ getE M.read ∧ₑ
    getE M.write ∧ₑ getE M.twist⟩

instance : ERep (Subbasis m n) :=
  ⟨fun Z => getE Z.basis ∧ₑ getE Z.push ∧ₑ getE Z.left⟩

/-- Presentation witnessing `TwistedPrimitive`. Gives:
* a smooth scheme of pure dimension d, and a closed immersion into projective
space (with frames for scheme and projective space);
* bases for middle cohomology as in thm:A;
* twist number and Betti matrix identifying X with the primitive subobject. -/
def primitivePresentation (X : Sys ⊥ n) : ETask :=
  SOME (A : DSch ℚ) (ι : EFI) (_ : AGFrame (PSpace.rel ι (Sp ℚ)))
    (e : A.obj ⟶ PSpace.rel ι (Sp ℚ)) (d : ℕ)
    (m : EFI) (r : (single A.obj).Frames cc d m) (t : ℤ), SOME f,
    ensureE (Smooth A.obj.π ∧ IsClosedImmersion e.hom ∧
      (∀ x, A.obj.π.rdim x = d) ∧ PrimitiveMap pp X e d r t f)
      (getE A ∧ₑ getE ι ∧ₑ schemeData (PSpace.rel ι (Sp ℚ)) ∧ₑ getE e ∧ₑ
        getE d ∧ₑ getE m ∧ₑ frameData r ∧ₑ getE t ∧ₑ getE f)

/-- After computing Betti data, also find paths witnessing the spanning properties. -/
def pathList (M : Front B n F I) : ETask :=
  FIND l : List (I × B.Loop),
    Submodule.span ℚ (M.readMove '' {p | p ∈ l}) = ⊤ ∧
    Submodule.span ℂ (M.writeMove '' {p | p ∈ l}) = ⊤

section

variable [EtaleAnFacts]

/-- Actual measurement; return Betti data. -/
def actualFront (V : Sys ⊥ n) : ETask :=
  SOME (B : L.Base) (F I : EFI) (R : Ribbon B n F I),
    ensureE (∃ H, Actual pp V R H)
      (getE B ∧ₑ getE F ∧ₑ getE I ∧ₑ getE R.toFront)

/-- Output task after twist, mixed clause. Return
* a measured space as a geometric expression (as in thm:A)
* front
* matrix of quotient map (rational Betti). -/
def mixedMeasurement (Y : Sys ⊥ n) : ETask :=
  SOME (m : EFI) (V : Sys ⊥ m), SOME q, ensureE (QuotientMap V Y q)
    (getE m ∧ₑ made (geoSeed pp) ⊥ V ∧ₑ actualFront pp V ∧ₑ getE q)

/-- Pure clause: return measured space as sum, front, projection and
splitting matrices, and primitive presentations. -/
def pureMeasurement (Y : Sys ⊥ n) : ETask :=
  SOME (l : EFI) (m : l → EFI) (V : ∀ i, Sys ⊥ (m i)), SOME q j,
    ensureE ((∀ i, Geometric pp ⊥ (V i)) ∧
      (∀ i, TwistedPrimitive pp (V i)) ∧ SplitMaps (RSys.iSum V) Y q j)
    (getE l ∧ₑ getE m ∧ₑ
      (INPUT i, made (geoSeed pp) ⊥ (V i) ∧ₑ primitivePresentation pp (V i)) ∧ₑ
      actualFront pp (RSys.iSum V) ∧ₑ getE q ∧ₑ getE j)

end

/-- Effective assertion. All inputs by representation (a finite index
set by its listing and equality test). -/
structure Algorithms [EtaleAnFacts] : Prop where
  mixed : Can (INPUT n : EFI, ALL X : Sys ⊥ n,
    sysPeriodData (Geometric pp) ⊥ X ⟶ₑ
    SOME N : ℤ, getE N ∧ₑ INPUT a : ℤ, ALL _ : N ≤ a,
      mixedMeasurement pp (X.tateTwist tateSys a))
  pure_case : Can (INPUT n : EFI, ALL (X : Sys ⊥ n) (_ : PurePart pp X),
    sysPeriodData (Geometric pp) ⊥ X ⟶ₑ
    SOME N : ℤ, getE N ∧ₑ INPUT a : ℤ, ALL _ : N ≤ a,
      pureMeasurement pp (X.tateTwist tateSys a))
  /-- For the inheritance statement, given front and any injective
  rational Betti matrix, saturate and compute the restricted front. -/
  restrict : Can (INPUT (B : L.Base) (n m F I : EFI)
    (M : Front B n F I) (b : Matrix n m ℚ),
    ALL _ : Function.Injective (b.map cc).mulVec,
    SOME Z, ensureE (Subbasis.Fits Z b M.basis)
      (getE Z ∧ₑ getE (M.limitQuotient Z)))
  loops (B : L.Base) (γ : B.Loop) : Can (getE γ)
  paths : Can (INPUT (B : L.Base) (n F I : EFI) (M : Front B n F I),
    ALL _ : M.Spans, pathList M)

def Result : Prop :=
  ∃ _ : EtaleAnFacts, Algorithms pp

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
