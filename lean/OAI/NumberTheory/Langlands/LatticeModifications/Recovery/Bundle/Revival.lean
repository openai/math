module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Reward

/-!
# Recovery in the scalar Ward

Consider an arithmetic seed category resolved at horizontal prices.
After forming an outer sample of paid counter passbooks,
these are the compatibility conditions we want for a
lift to **scalar-invertible** objects of the counter merger.

The input arrow `f` to the outer sample of bare seed categories
is a scanning (observation) map: arithmetic sections at the
full scale go to the sample of sections at the window scales.

The recovery `l` goes from these arithmetic sections directly into
the counter merger.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery

open _root_.CategoryTheory DG Lab _root_.Filter Wall
open Venue (mix mixMap PoolLeg)

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}

/-- A family of counter passbooks. -/
structure Bundle (U : UFrame I) (Q : Counter S σ) where
  B : I → Scene (orthant σ)
  n : Seal.Mode
  P : ∀ i, (B i).Passbook Q.dir

namespace Bundle

variable {U : UFrame I} (b : Bundle U Q)

abbrev flat (i : I) := (b.B i).sec b.n
abbrev T (i : I) := (b.P i).till
abbrev paid (i : I) := (b.T i).home
abbrev mixFlat := mix U b.flat
abbrev merger := Till.merger U b.T
abbrev sun := Till.arrow U b.T Q.desk.top

/-- A windowwise agreeing comparison. For instance:
passbook ticket from bare to deferred ← delay from paid to deferred. -/
structure Square (b : Bundle U Q) where
  D : I → Venue (orthant σ)
  h : ∀ i, (b.paid i).C ⟶ (D i).C
  k : ∀ i, (b.flat i).C ⟶ (D i).C
  r : ℝ
  s : ℝ
  paid : PoolLeg U b.paid D Q.dir.old h r
  flat : PoolLeg U b.flat D (.id σ) k s
  agrees : ∀ᶠ i in U.f, Nonempty (((b.B i).gen b.n).post (k i).h ≅
    (b.P i).seed.post (h i).h)

variable {b} in
abbrev Square.H (s : b.Square) := mixMap U b.paid s.D s.h

variable {b} in
abbrev Square.K (s : b.Square) := mixMap U b.flat s.D s.k

/-- `l` is a revival of `f`: lifts **all** arithmetic sections into Ward,
shows prices at every lift, and commutes with agreeing comparisons. -/
structure Revival (f : (A.sec m).C ⟶ b.mixFlat.C) (l : (A.sec m).C ⟶ b.merger.C) :
    Prop where
  runs : ∀ ⦃z⦄, z ∈ Q.cone.tube →
    l.Shows ((A.sec m).P.price (Q.width z)) (b.merger.P.price z) 1
  ward (X) : b.sun.Ward (l.obj X)
  comm (s : b.Square) : f ≫ s.K = l ≫ s.H
  paid (s : b.Square) : ∀ ⦃z⦄, z ∈ (orthant σ).tube →
    (l ≫ s.H).Shows ((A.sec m).P.price z) ((mix U s.D).P.price z) s.r

end Bundle
end OAI.NumberTheory.Langlands.LatticeModifications.Recovery
