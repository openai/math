module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC.Extension
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC.Bootstrap
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RecMatch.Match

/-! Assembly given globalization of fields, analytic ratios, and the local inputs. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC

open RepresentationTheory.Langlands

open BZ FiniteRS

class Fields : Prop where
  realize (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L] :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (v : FinPlace F),
      Nonempty (ContinuousRingEquiv v.Comp L)
  globalize {F : Type} [Field F] [NumberField F] (v : FinPlace F)
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (f : v.Comp →+* L) (hf : Continuous f) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (g : F →+* E)
      (w : FinPlace E) (e : ContinuousRingEquiv L w.Comp),
      (∀ u, u.restrict g = v ↔ u = w) ∧
      ∀ x, e (f (algebraMap F v.Comp x)) = algebraMap E w.Comp (g x)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasCoeff K]
  [HasLoc K] [WeakRec K] [Corr K] [LocMackey K] [IndUnitary K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
  [ScRec.AllFormal] [AllClassification] [LocalTate] [LocalReciprocity]
  [PairTheory] [Single] [Lifts] [Fields] [ScRec.Balanced]
  (R : Ratio K)

include R

lemma Ratio.weil (v : FinPlace F) :
    ∀ ψ, ψ ≠ 1 → IsWeilEpsilon ψ ((r K ι v).WeilPre ψ) := by
  apply ScRec.isWeilPre
  intro L _ _ _ f hf χ
  obtain ⟨E,_,_,g,w,e,h,he⟩ := Fields.globalize v f.base hf
  let a := MotionArc.incl (ι := ι) K (.of g) rfl
  let p := Passage.of e
  let l : Lift a.f.base v w := ⟨p.f.comp f,p.cont.comp hf,he⟩
  rw [← ScRec.phase_transport _ f hf χ p,← ScRec.phase_transport _ f hf 1 p,
    LocalChar.transport_one]
  exact R.phase a v w h l _

lemma Ratio.good (v : FinPlace F) : (r K ι v).Good :=
  ScRec.good_of_matches _ (R.weil ι v) (R.usc ι v)

variable [Theory] [GK.Theory] [Mirabolic.Theory] [Mirabolic.EmbeddingTheory]
  [HasNonarchAdmissibility]

lemma Ratio.canonical (L : Type) [NontriviallyNormedField L] [LocalFld L]
    [IsUltrametricDist L] : Canonical L := by
  obtain ⟨E,_,_,w,⟨e⟩⟩ := Fields.realize L
  let i := ClosureHom.of (algebraMap ℚ E)
  exact transport e (LLC.canonical (fun _ h => ⟨_,R.weil i w _ h⟩) (R.good i w))

theorem Ratio.llc : LocalReciprocityGL ∧ RecMatch K := by
  refine ⟨reciprocity R.canonical, ⟨?_⟩⟩
  intro F _ _ ι n _ π v
  rw [(R.canonical _).localRec_eq (R.good ι v)]
  exact loc _ _ _ _

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC
