module

public import OAI.NumberTheory.Langlands.WindowTight

/-!
# Shifting by a prior

Version of AJ:prior needed here (one-axis version).
At a prime, take constant-height slots on a whole-fiber
cell (with a little room in time). For each prior one can shift
to the grade above that prior; by generic graphs after a
spectator; commuting with restrictions and endomorphisms; carrying jets.
On residue the shifts still give arrows and have arbitrarily
small absolute rank defect uniformly over all thicknesses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections
open scoped Ac

section
variable {D : Ac} [Tensor D] (S : WireSys D) {X Y : D}

/-- Attaching a spectator to a cut relation. -/
def relR (g : S.pred (bip X Y)) (E : D) : S.pred (bip (X ⊗ₒ E) (Y ⊗ₒ E)) :=
  S.map (bip.lift (bip.fst ▷ₐ E) (bip.snd ▷ₐ E)) (S.ten.cyl E g)

/-- Attaching a spectator on the left. -/
def relL (E : D) (g : S.pred (bip X Y)) : S.pred (bip (E ⊗ₒ X) (E ⊗ₒ Y)) :=
  S.map (bip.lift (E ◁ₐ bip.fst) (E ◁ₐ bip.snd)) (S.ten.lcyl E g)
end

namespace Tower.Level.IsTape

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)

/-- Jet with a spectator. -/
def jetR (f : Profile L.K) {X} (x : L.unary.pred X) (E : B.R.N) :
    L.unary.pred (X ⊗ₒ (hl.tight f ⊗ₒ E)) :=
  L.unary.map (tAssoc _ _ _).hom (L.unary.ten.cyl E (hl.jet _ f x))

structure PriorLift (q p : Nat.Primes) (χ : L.CompactPt) (C : Profile.Cell L.K) (b ε : ℝ) where
  E : B.R.N
  mass : L.unary.mass E = 1
  shift (a : ℝ) : L.unary.pred
    (bip (hl.tight (C.layer a) ⊗ₒ E) (hl.tight (C.layer (a+b)) ⊗ₒ E))
  arrow {a} (ha : 0 ≤ a) : IsArrow L.unary.toRawPP (shift a)
  residue_arrow {a} (ha : 0 ≤ a) : IsArrow L.unary.toRawPP (χ.residue (shift a))
  ker_le {a} (ha : 0 ≤ a) : rk (L.unary.ker (χ.residue (shift a))) ≤ ε
  jet {a} (ha : 0 ≤ a) {X} (x : L.unary.pred X) :
    L.unary.image (relL L.unary X (shift a)) (hl.jetR (C.layer a) x E) ≤
      hl.jetR (C.layer (a+b)) x E
  land {a} (ha : 0 ≤ a) :
    L.unary.ran (shift a) ≤ L.unary.ten.cyl E
      (L.unary.ker (hl.rest q (C.layer (a+b)) (C.layer b)))
  rest {a d} (ha : 0 ≤ a) (had : a ≤ d) :
    L.unary.seq (shift d) (relR L.unary (hl.rest q (C.layer (d+b)) (C.layer (a+b))) E) =
      L.unary.seq (relR L.unary (hl.rest q (C.layer d) (C.layer a)) E) (shift a)
  endom {a s} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    L.unary.seq (shift a) (relR L.unary (hl.endom q p (C.layer (a+b)) s) E) =
      L.unary.seq (relR L.unary (hl.endom q p (C.layer a) s) E) (shift a)
  invariance {a} (ha : 0 ≤ a) {g : L.K}
      (hg : ∀ c, (C.layer c).right (1,g) = C.layer c) :
    L.D.action.act (1,g) (shift a) = shift a

def Prior : Prop :=
  ∀ {q}, q ∈ t.uses → ∀ {p}, p ∈ t.uses → q ≠ p →
    ∀ {χ : L.CompactPt}, χ.label = some p →
      ∀ {C}, L.Whole χ p C →
        ∀ {i j}, j - i < logPrime p → (∀ z ∈ C, z.1.toAdd ∈ Set.Icc i j) →
          ∀ {b ε}, 0 < b → 0 < ε → Nonempty (hl.PriorLift q p χ C b ε)

end Tower.Level.IsTape

class HavePrior : Prop extends HaveTight where
  prior {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l) :
    hl.Prior

namespace Tower.Level.IsTape
export HavePrior (prior)
end Tower.Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve
