module

public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.LocalDefs
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Contact
import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
import OAI.NumberTheory.Langlands.LocalLaws
import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
import OAI.NumberTheory.Langlands.PicardLoc
import OAI.NumberTheory.Langlands.LocalWeil.Topology
import OAI.NumberTheory.Langlands.SecondCountable

/-!
# Tower choice of full local presentations

Upon `HaveStabilizers`, we have enough data to make choices, even before we
know any laws: we can refer to the contact data (no laws needed) by
Stabilizers, and to Picard unambiguously via PicardLoc. This way we
do not force users of localizations to depend on the contact spine.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open GlobalLanglandsGroup

private theorem dummy (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] :
    Nonempty (FullLocal K) :=
  ⟨{ finite := fun {_} _ _ {_} {v} _ =>
       { W := LocalWeil v.Comp
         proj := .id _
         loc := 1 }
     infinite := fun _ => 1 }⟩

variable [HaveStabilizers] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

open TopologicalSpace


private def Fits [SecondCountableTopology T.K] [HasContact T.K] : Prop :=
  ∀ x : PlacePt T.K, x.contact = Tower.Level.full.contact x.asCompactPt

/-- Choice quality, uniformly in later hypotheses. -/
private def Quality (L : FullLocal T.K) : Prop :=
  letI := L
  ∀ [SecondCountableTopology T.K] [HasContact T.K] [HasPicard T.K] [PicardLoc T.K],
    Fits T →
    FullLocalLaws T.K ∧ FullLocalPicard T.K ∧ FullFiniteContact T.K ∧ FullArchContact T.K

/-- The choice does not depend on any results on contact or Picard yet. -/
@[no_expose] public instance towerFullLocal : FullLocal T.K :=
  letI := dummy T.K
  Classical.epsilon (Quality T)

variable [SecondCountableTopology T.K]

private theorem unique_fit {a b : HasContact T.K}
    (ha : letI := a; Fits T) (hb : letI := b; Fits T) : a = b := by
  cases a
  cases b
  congr
  funext x
  exact (ha x).trans (hb x).symm

variable [PrimeDistribution T.K]

omit [SecondCountableTopology T.K] in
private theorem unique_picard {a b : HasPicard T.K}
    (ha : letI := a; PicardLoc T.K) (hb : letI := b; PicardLoc T.K) : a = b := by
  cases a
  cases b
  congr
  funext F _ _ ι
  exact (ha.isPicardMap ι).unique (hb.isPicardMap ι)

/-- Upgrade existence (under any sufficient hypotheses) to actual laws.
Available via `import all` in the closure file. -/
theorem towerFullLocal_spec
    [a : HasContact T.K] [b : HasPicard T.K] [hb : PicardLoc T.K]
    (ha : ∀ x : PlacePt T.K, x.contact = Tower.Level.full.contact x.asCompactPt)
    (h : ∃ L : FullLocal T.K,
      letI := L
      FullLocalLaws T.K ∧ FullLocalPicard T.K ∧ FullFiniteContact T.K ∧ FullArchContact T.K) :
    FullLocalLaws T.K ∧ FullLocalPicard T.K ∧ FullFiniteContact T.K ∧ FullArchContact T.K := by
  have ex : ∃ L, Quality T L := by
    obtain ⟨L,hL⟩ := h
    refine ⟨L, ?_⟩
    dsimp only [Quality]
    intro _ a' b' hb' ha'
    cases unique_fit T (a := a) (b := a') ha ha'
    cases unique_picard T (a := b) (b := b') hb hb'
    exact hL
  have hQ : Quality T (towerFullLocal T) := Classical.epsilon_spec ex
  exact hQ ha

end OAI.NumberTheory.Langlands.FundamentalCurve
