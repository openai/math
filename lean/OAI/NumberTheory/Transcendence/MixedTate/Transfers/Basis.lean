module

public import OAI.NumberTheory.Transcendence.MixedTate.Transfers.Rational
public import OAI.NumberTheory.Transcendence.MixedTate.Transfers.Elementary
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Identification of finite correspondences (statement)

In characteristic zero for smooth schemes, the geometric-points presentation
gives exactly ordinary finite correspondences. This is the **basis** part of
the identification: we provide linear and additive equivalences identifying
respectively the rational and effective correspondences, with coefficient
formula via generic fibers, and the generators have the expected support in
every geometric fiber (elementary correspondence `E` takes `s` to the
specialization multiset of `E` at `s`).

See also the composition part (Serre multiplicities).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Transfers

variable {k : Type} [Field k] {S X Y : SchFT k}

open scoped Classical

structure BasisData (S X : SchFT k) where
  gen : Elementary S X → Cycle S X
  lift (E : Elementary S X) :
    ∃ c : Cycle S E.V,
      (∀ s v, v ∈ c s ↔ E.proj.pt v = s) ∧
      (∀ s : GP S, s.val.support ∈ genericPoints S.X → (c s).Nodup) ∧
      Cycle.post E.arrow c = gen E
  gen_count (E : Elementary S X) (s : GP S) (x : GP X)
    (hs : s.val.support ∈ genericPoints S.X) :
    (gen E s).count x =
      if (SFT.pairPt s x).val.support = E.η then 1 else 0
  equivCycle : Cycle S X ≃+ Multiset (Elementary S X)
  equivCycle_gen (E : Elementary S X) : equivCycle (gen E) = {E}
  repr : Corr S X ≃ₗ[ℚ] (Elementary S X →₀ ℚ)
  repr_gen (E : Elementary S X) : repr (gen E).toCorr = Finsupp.single E 1
  repr_toCorr (c : Cycle S X) : repr c.toCorr = qcount (equivCycle c)
  coeff (c : Corr S X) (s : GP S) (x : GP X) (E : Elementary S X)
    (he : (SFT.pairPt s x).val.support = E.η) : c s x = repr c E
  exists_pair (E : Elementary S X) :
    ∃ (s : GP S) (x : GP X), s.val.support ∈ genericPoints S.X ∧
      (SFT.pairPt s x).val.support = E.η

/-- Identification of correspondences (basis part). -/
class BasisResult : Prop where
  nonempty {k : Type} [Field k] [CharZero k] (S X : SchFT k)
      [Smooth S.π] : Nonempty (BasisData S X)

/-! ## Degree and independence -/

/-- Constant degree. -/
def Cycle.HasDegree (c : Cycle S X) (n : ℕ) : Prop :=
  ∀ s, (c s).card = n

def Cycle.Indec (c : Cycle S X) : Prop :=
  c ≠ 0 ∧ ∀ a b, a + b = c → a = 0 ∨ b = 0

class DegreeResult : Prop where
  degree {k : Type} [Field k] [CharZero k] {S X : SchFT k}
      [Smooth S.π] [ConnectedSpace S.X] (c : Cycle S X) : ∃ n, c.HasDegree n
  degree_one {k : Type} [Field k] [CharZero k] {S X : SchFT k}
      [Smooth S.π] {c : Cycle S X} (h : c.HasDegree 1) : ∃ f : S ⟶ X, Cycle.graph f = c
  independent {k : Type} [Field k] [CharZero k] (S X : SchFT k) [Smooth S.π] :
    LinearIndependent ℚ (fun c : {c : Cycle S X // c.Indec} => c.val.toCorr)

end OAI.NumberTheory.Transcendence.MixedTate.Transfers
