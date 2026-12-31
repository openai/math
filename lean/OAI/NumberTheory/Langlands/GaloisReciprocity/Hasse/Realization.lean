module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Setup
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Test
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.RepTrace.Cyclic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Realization
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Trace

/-!
# Tests on étale realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


variable {ℓ : ℕ} [Fact ℓ.Prime] [Cohomology] [FiniteDimensionality]
  {F K E : Type} [Field F] [Field K] [Field E]

open FRep

section

variable (ℓ) (m : ℕ)
  (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [NeZero (ℓ : Ω)]

/-- Extend pullback to algebraic coefficients. -/
def barPull {X Y : Var F} (f : X.obj ⟶ Y.obj) :
    (Y.bar ℓ m Ω).Hom (X.bar ℓ m Ω) :=
  FRep.Hom.baseChange (QpBar ℓ) (Var.pull ℓ m Ω f)

lemma barPull_comp {X Y Z : Var F} (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    barPull ℓ m Ω (f ≫ g) = (barPull ℓ m Ω f).comp (barPull ℓ m Ω g) := by
  unfold barPull
  rw [Var.pull_comp]
  exact FRep.Hom.baseChange_comp _ _ _

variable {ℓ}

def RepTrace.test (T : RepTrace (QpBar ℓ) (Ω ≃ₐ[F] Ω)) :
    TraceTest F (QpBar ℓ) :=
  fun X g => T.val (X.bar ℓ m Ω) (barPull ℓ m Ω g)

end

/-- ABI: descent for the canonical étale tests in characteristic zero. -/
def TestDescent : Prop :=
  ∀ (F : Type) [Field F] [CharZero F]
    (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ)
    (T : RepTrace (QpBar ℓ) (AbsGal F)),
    (T.test m (AlgClosure F)).Descent


namespace CoeffSystem

section
-- Elementary comparisons: one or two base changes.
variable {k : Type} [Field k]

omit [Cohomology] [FiniteDimensionality] in
lemma test_change (L : CoeffSystem F E) (f : F →+* K)
    (t : TraceTest F k) (u : TraceTest K k) (j : E →+* k) (d : Bool)
    (h : ∀ (X : Var F) (Y : Var K) (b : X.BaseOver f Y) g,
      t X g = u Y (b.lift g)) :
    L.test t j d = (L.change f).test u j d := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let P := L.obj i
  change P.test t j d = (P.change f).test u j d
  unfold Datum.test
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun g _ => ?_)
  rw [h _ _ (P.baseOver f), ← P.right_change]
  rfl

omit [Cohomology] [FiniteDimensionality] in
lemma test_pair (d : ℕ) {R : Type} [CommRing R] (L : CoeffSystem R E)
    (f : R →+* F) (g : R →+* K)
    (t : TraceTest F k) (u : TraceTest K k) (j : E →+* k) (dual : Bool)
    (hd : ∀ i, PureDim ((L.obj i).change f).total.obj.left d)
    (h : ∀ (X : Var R) (Y : Var F) (Z : Var K) (a : X.BaseOver f Y) (b : X.BaseOver g Z),
      PureDim Y.obj.left d → ∀ r, t Y (a.lift r) = u Z (b.lift r)) :
    (L.change f).test t j dual = (L.change g).test u j dual := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let P := L.obj i
  change (P.change f).test t j dual = (P.change g).test u j dual
  unfold Datum.test
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun g' _ => ?_)
  erw [P.right_change, P.right_change,
    h _ _ _ (P.baseOver f) (P.baseOver g) (hd i)]
  rfl

end

variable [NumberField F] (σ : E →+* ℂ) (m : ℕ) (ι : QpBar ℓ ≃+* ℂ)

/-- Evaluation for arbitrary cyclic trace on Galois representations. -/
lemma weight (T : RepTrace (QpBar ℓ) (AbsGal F))
    (L : CoeffSystem F E) (dual : Bool) :
    T.weight ((if dual then L.system.dual else L.system).rep σ m ι) =
      (L.map σ).test (T.test m (AlgClosure F)) ι.symm.toRingHom dual := by
  rw [System.rep, System.V, RepTrace.weight, T.cyclic.pi_id]
  cases dual
  all_goals
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Piece.trace_V _ _ _ T.cyclic]
    let P := L.obj i
    change _ = (P.map σ).test (T.test m (AlgClosure F)) _ _
    unfold Datum.test
    rw [Nat.card_eq_fintype_card]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun g _ => ?_)
    refine congrArg (_ * ·) ?_
  · exact congrArg ι.symm (FRep.char_map P.U σ g).symm
  · change (ι.symm.toRingHom.comp σ) (P.U.dual.char g) = _
    erw [FRep.char_dual]
    exact congrArg ι.symm (FRep.char_map P.U σ _).symm

lemma iso_of_identification (h : TestDescent) {E' : Type} [Field E'] (σ' : E' →+* ℂ)
    {L : CoeffSystem F E} {M : CoeffSystem F E'}
    (r : (L.map σ).Identification (M.map σ')) :
    (L.system.rep σ m ι).Iso (M.system.rep σ' m ι) := by
  refine RepTrace.iso_of (fun T => ?_)
  exact (L.weight σ m ι T false).trans
    ((r.test_eq _ false (h F ℓ m T)).trans (M.weight σ' m ι T false).symm)

end CoeffSystem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
