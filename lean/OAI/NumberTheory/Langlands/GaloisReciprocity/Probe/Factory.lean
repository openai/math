module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial
public import OAI.NumberTheory.Langlands.Matched
public import OAI.NumberTheory.Langlands.Reel.Film
public import OAI.NumberTheory.Langlands.Reel.Quality
public import OAI.NumberTheory.Langlands.Origins
public import OAI.ArithmeticGeometry.Langlands.Word.Red

/-!
# Packet manufacture for local probes

Interface from P7 and P8's initial reciprocity to P8-local arithmetic.
Choose hub first, then after choosing wire and modulation obtain packet
data throughout the resulting reel. One can accommodate an arbitrary
finite seed of coefficients, and an arbitrary extra field to record.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open ArithmeticGeometry.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S}
  {D : Hub}

/-- Package for probe d at hub D. -/
structure Print (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    (d : ProbeData ι S) (D : Hub) where
  C : Reel K
  F : C.Film D
  τ : ∀ i, C.Tint D (d.size i)
  depth : ℕ

/-- Notation for simultaneous local and archimedean output of one
integral scalar. -/
def Buffered (D : Hub) (x : D.K) (z : ℂ) : Prop :=
  ∃ a : D.R, ↑(D.loc a) = x ∧ D.active a = z

/-- The calibration properties of a print. -/
structure Print.Sound (X : Print K d D)
    (P : d.I ⊕ d.J → Param (galMask K S))
    (w : d.Wire D.K) (m : Modulation S) : Prop where
  quality : X.C.Quality D.ℓ
  film : X.F.Valid
  tint (i) : (X.τ i).Valid X.depth
  zero (i) : (X.τ i).w = 0
  /-- The mask quotient realizes S. -/
  mask (g) : X.C.mask.proj g = 1 ↔ g ∈ S
  index : X.C.mask.d = S.toSubgroup.index
  /-- The base already covers all the width-zero colors. -/
  cover : LieQuotient.artin K (X.C.F 0) ≤ X.C.base
  desc {g g' : S} (h : (X.C.F 0).proj g = (X.C.F 0).proj g') :
    d.x g = d.x g' ∧ d.y g = d.y g' ∧ m.b g = m.b g'
  /-- Compact mask characters match. Input here is the actual label; take
  k equal to *inverse* relative label. -/
  char (i) (k : galMask K S) :
    ((X.τ i).T (X.C.base.proj k)).trace = (P i).char k
  /-- Word calibration matrix lifts to physical wire.rho on projection fibers. -/
  red (i) (k : ℕ) (g : S) (a b) :
    Word.Red (w.rho g i a b) ((X.τ i).V k ((X.C.F k).proj g) a b)
  cold (p g i) : Buffered D (w.α p g i) (d.coldCoeff p g i)
  hot (p g i) : Buffered D (w.β p g i) (d.hotCoeff p g i)

/-- Packet manufacture for local probes. -/
class PrintFactory (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] : Prop where
  make :
    ∀ {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
      {S : OpenSubgroup (AbsGal ℚ)} (d : ProbeData ι S)
      (P : d.I ⊕ d.J → Param (galMask K S)),
      d.Basic → (∀ i, Reel.Matched ι 0 (d.V i) (P i)) →
      ∀ (A : Set (QpBar ℓ)), A.Finite →
        ∃ (D : Hub) (σ : D.K →+* QpBar ℓ),
          D.ℓ.val = ℓ ∧ Isometry σ ∧ A ⊆ Set.range σ ∧
          ∀ (w : d.Wire D.K), w.Valid σ →
            ∀ m : Modulation S, m.Basic →
            ∀ (F : GField) (bad : Finset Nat.Primes) (O : Origins K),
              ∃ X : Print K d D, X.Sound P w m ∧ F ≤ X.C.F 0 ∧
                Disjoint X.C.good (bad : Set Nat.Primes) ∧ X.C.Realizes O

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
