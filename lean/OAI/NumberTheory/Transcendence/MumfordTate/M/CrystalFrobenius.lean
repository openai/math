module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Specialize
public import OAI.NumberTheory.Transcendence.MumfordTate.F.LogOp
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Matrix
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC

/-!
# A relative Frobenius compatibility predicate

Input to the construction of a crystal gauge. Requires a relative de Rham
matrix in the slope ring, fixing the marked series; a specialization formula
at Teichmüller points using Frobenius on the crystalline periods.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open F Deep Arith.Local Filter
open Module (Basis)

variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]

/-- The dR→ET matrix belongs to the crystalline period ring;
in the dR basis, the matrix of Frobenius is `G`. -/
def FrobEquation (P : Matrix I I (BDPlus p)) (G : Matrix I I (Qpbar p)) : Prop :=
  ∃ C : Matrix I I (BC p),
    C.map (BC p).val = P.map (BD.inc p) ∧
    (C.map BC.φ).map (BC p).val = P.map (BD.inc p) * G.map (algebraMap _ (BD p))

namespace Stage

variable (S : Stage)

/-- Specialization formula and fixed-series property of a relative
Frobenius matrix. At points we can work in any étale basis. -/
structure IsFrob (pp : PP) (e : S.C.AffBasis S.r I) (K : SlopeKit S.base p)
    (G : Matrix I I (SlopeRing S.base p)) : Prop where
  fixed : (G.map Subtype.val).mulVec (phi p ∘ cuspCp p ∘ S.series e) =
    cuspCp p ∘ S.series e
  teich (a : F.Integers p) (ht : IsTeich a) (ha : S.base.Ordinary a)
      (x : Qpbar p) (hx : S.On x) (he : algebraMap _ ℂ_[p] x = a)
      (b : Basis I ℚ_[p] ((S.atPt x).ET p S.r)) :
    ∃ G₀ : Matrix I I (Qpbar p),
      G₀.map (algebraMap _ ℂ_[p]) = G.map (K.point a ha) ∧
      FrobEquation (pp.matrix (fun i => S.specialize x hx (e i)) b) G₀

end Stage

def FrobeniusMatrix (pp : PP) : Prop :=
  ∀ (S : Stage) {I : Type} [Fintype I] (e : S.C.AffBasis S.r I),
    ∀ᶠ p : Nat.Primes in cofinite,
      letI : Fact (Nat.Prime p) := ⟨p.2⟩
      ∀ K : SlopeKit S.base p, ∃ G, S.IsFrob pp e K G

end OAI.NumberTheory.Transcendence.MumfordTate.M
