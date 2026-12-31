module

public import OAI.NumberTheory.Langlands.FunArtin
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Zeros
public import OAI.NumberTheory.Langlands.ArtinAPI
public import OAI.NumberTheory.Langlands.RankOne
public import OAI.NumberTheory.Langlands.EulerData.IsInduction.InductionDefs

/-! Analytic statements P6 fun:adjunction, fun:inductionfactors and fun:artin. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

namespace Isobar

def standardData (I : Isobar F) : EulerData F :=
  I.pair (of (UCusp.trivial F))

def standardEps (I : Isobar F) : ℂˣ :=
  I.pairRootNumber (of (UCusp.trivial F))

lemma standardData_of {n : ℕ} [NeZero n] (π : UCusp F n) :
    (of π).standardData = π.pair (UCusp.trivial F) := by
  simp [standardData, pair, of]; rfl

end Isobar

namespace Fun

open Langlands

/-- P6 fun:adjunction, analytic identity. -/
structure PairingOrder (F : Type) [Field F] [NumberField F] : Prop where
  continuation (A B : Isobar F) : (A.pair B).HasContinuation
  ord (A B : Isobar F) :
    A.pairing B = - (A.pair B.dual).completedCentered.ord 1

open Classical in
/-- P6 fun:inductionfactors. -/
structure InductionFactors (f : F →+* E) (B : Isobar E) : Prop where
  smaller : (B.ai f).standardData.HasContinuation
  larger : B.standardData.HasContinuation
  inductionLaw : (B.ai f).standardData.IsInduction f B.standardData
  infinite (v : InfinitePlace F) :
    (B.ai f).standardData.localInfinite v =
      ∏ w : InfinitePlace E with w.comap f = v, B.standardData.localInfinite w
  completed : (B.ai f).standardData.completedCentered = B.standardData.completedCentered
  eps : (B.ai f).standardEps = B.standardEps

open Langlands.WeilDegree

/-- Artin Euler data, geometric convention. -/
def geometricArtin (P : Param (AbsGal F)) := artinEuler P.dual 1

def inertiaInvariants (P : Param (AbsGal F)) (v : FinPlace F) :=
  (P.galoisLocal v).fixed (inertia _)

def artinLocalConductor (P : Param (AbsGal F)) (v : FinPlace F) : ℝ :=
  P.dim - (inertiaInvariants P v).dim + (P.galoisLocal v).swan

/-- Explicit specification by the classical local factors. -/
structure ArtinFactors (P : Param (AbsGal F)) : Prop where
  conductor :
    (geometricArtin P).conductor =
      |(discr F : ℝ)| ^ P.dim * ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ artinLocalConductor P v
  almost : ∀ᶠ v in Filter.cofinite, artinLocalConductor P v = 0
  roots (v : FinPlace F) (φ : LocalWeil v.Comp) (h : deg φ = -1) :
    (geometricArtin P).roots v = (inertiaInvariants P v).roots φ
  real (v : InfinitePlace F) (hv : absDegree v.Comp = 1) :
    (geometricArtin P).arch v = (P.roots (artinConj v)).map (fun z ↦ if z = 1 then 0 else 1)
  complex (v : InfinitePlace F) (hv : absDegree v.Comp = 2) :
    (geometricArtin P).arch v = P.dim • ({0,1} : Multiset ℂ)

/-- P6 strong Artin, including general clearing statement. -/
structure StrongArtin (F : Type) [Field F] [NumberField F] : Prop extends ArtinTransfer F where
  data (P : Param (AbsGal F)) : (artinLift P).standardData = geometricArtin P
  factors (P : Param (AbsGal F)) : ArtinFactors P
  continuation (P : Param (AbsGal F)) : (geometricArtin P).HasContinuation
  cleared (P : Param (AbsGal F)) :
    ((linearFactor 0 * linearFactor 1) ^ (Param.homDim 1 P) *
      (geometricArtin P).completedCentered).EntireOrderOne
  entire (P : Param (AbsGal F)) (h : P.Simple) (hne : P ≠ 1) :
    (geometricArtin P).completedCentered.EntireOrderOne

/-- Extracting the individual unitary cuspidal. -/
lemma StrongArtin.cusp (h : StrongArtin F) (P : Param (AbsGal F)) (hs : P.Simple)
    {n : ℕ} [NeZero n] (hd : P.dim = n) :
    ∃ π : UCusp F n,
      (∀ τ : UCusp F n, τ.params = P.galoisFamily ↔ τ = π) ∧
      π.pair (UCusp.trivial F) = geometricArtin P := by
  have L := h.solves P
  have hr : (artinLift P).rank = n := L.rank.trans hd
  obtain ⟨π,hπ⟩ := (Isobar.cuspidal_iff_of _ hr).mp ((h.cuspidal P).mpr hs)
  refine ⟨π, ?_, ?_⟩
  · intro τ
    rw [← Isobar.params_of, ← Isobar.of_inj, ← hπ]
    exact ⟨fun e ↦ L.unique _ (by rw [e]; intro; rfl), fun e ↦ e ▸ L.params⟩
  · rw [← Isobar.standardData_of, ← hπ, h.data]

end Fun
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
