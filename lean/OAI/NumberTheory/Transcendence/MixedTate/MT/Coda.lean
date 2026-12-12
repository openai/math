module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Motifs
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Window
public import OAI.NumberTheory.Transcendence.MixedTate.MT.ChangeLaw
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Coda for effective mixed Tate motives

Apply saturation and passage to the algebraic numbers to conclude:

* Tate vanishing
* full faithfulness and subobject lifting
* generation by ordinary paths.

And by the change law get vanishing and full faithfulness for
subfields too.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open MumfordTate DAgm Groups DAK PathSpan Curves

structure Success {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (s : k →+* ℂ) [Instruments] : Prop where
  basic : (perform s).Basic
  range : Range k
  full : (perform s).Full

abbrev standardPlace := algebraMap qbar ℂ

/-- Saturation inputs. -/
class Ensemble : Prop extends Instruments where
  tc : TwistCancel
  facts : FieldFacts
  cont : Continuity
  compare : HComparisonTheorem
  path : ArchPathRealization
  spanning : SpanningTheorem
  logs : Example.KummerFrames

theorem Ensemble.assemblyStep [Instruments] [TwistCancel] [FieldFacts] [Continuity] [HComparisonTheorem]
    (path : ArchPathRealization) (spanning : SpanningTheorem) (logs : Example.KummerFrames) :
    Ensemble where
  tc := inferInstance
  facts := inferInstance
  cont := inferInstance
  compare := inferInstance
  path := path
  spanning := spanning
  logs := logs

attribute [local instance] Ensemble.tc Ensemble.facts Ensemble.cont Ensemble.compare
variable {k l : Type} [Field k] [Field l]

section
variable [CharZero k] [Algebra.IsAlgebraic ℚ k] {s : k →+* ℂ} [Instruments]

lemma Success.clear (ok : Success s) : (perform s).Clear :=
  (perform s).clear_of_range ok.basic ok.range

lemma Success.sub (ok : Success s) : (perform s).Sub :=
  have := ok.clear
  ok.full.sub

lemma Success.ff (ok : Success s) {M N : DAgm k}
    (x : Heart (Qpos k) M) (y : Heart (Qpos k) N) :
    FFAt (perform s).H M N :=
  have := ok.clear
  ⟨fun _ _ h => (perform s).faithful x y (congrArg RSys.Pred.Hom.val h),
    ok.full.surj x y⟩

variable [CharZero l] [Algebra.IsAlgebraic ℚ l] (t : l →+* ℂ) (u : k →+* l)

def performs (hu : t.comp u = s) :
    (perform s).H ≅ baseChange (Sp.map u) ⋙ (perform t).H :=
  (asIso (Arch.bcNat hu 0)).symm

lemma Success.smaller [ChangeLaw] [FieldFacts] [TwistCancel]
    (ok : Success t) (hu : t.comp u = s) : Success s := by
  have c := ChangeLaw.desc (Sp.map u) ok.range
  refine ⟨KStage.basic _, c.range, ?_⟩
  intro M N x y f h
  have b := KStage.carries (Sp.map u)
  have ff : FFAt (perform s).H M N :=
    ((ok.ff (b.heart x) (b.heart y)).comp_iff_left.mpr
      (c.ff (isMT_iff.mpr x) (isMT_iff.mpr y))).natIso (performs t u hu).symm
  obtain ⟨g, hg⟩ := ff.2 ⟨f, h⟩
  exact ⟨g, congrArg RSys.Pred.Hom.val hg⟩

end

variable [Ensemble]

lemma complex_success [NumberField k] [IsTotallyComplex k] (s : k →+* ℂ) :
    Success s ∧ (perform s).Generated := by
  have upper := KStage.upper k
  obtain ⟨r, g, w⟩ := (perform s).saturation upper (perform_kummer s Ensemble.logs)
    (perform_rich s Ensemble.path) Ensemble.spanning
  have := (perform s).clear_of_upper upper
  exact ⟨⟨upper.toBasic, r, (w.test (perform_absolute s)).full⟩, g⟩

open KStage

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

lemma union_success (r : ∃ a : k, a^2 = -1) (s : k →+* ℂ) :
    Success s ∧ (perform s).Generated := by
  have stages (j : Little k) := complex_success (s.comp (emb j))
  have c := complete r (fun j => (stages j).1.range)
  let bc (j : Little k) :
      (perform (s.comp (emb j))).H ≅ (finiteSupply k).F j ⋙ (perform s).H :=
    performs s (emb j) rfl
  refine ⟨⟨basic _, c.range, ?_⟩, ?_⟩
  · intro M N x y
    obtain ⟨j, X, Y, v, w, ⟨e⟩, ⟨d⟩⟩ := c.joint x y
    exact (stages j).1.full.lift (bc j) v w e d
  · intro p cc t hits M x
    obtain ⟨j, X, v, ⟨e⟩⟩ := c.model x
    exact cc.iso ((stages j).2 p cc t (hits.smaller (emb j) rfl) v)
      ((Score.compatible_iso (bc j) _).trans ((perform s).sys_iso e))

lemma standard_success :
    Success standardPlace ∧ (perform standardPlace).Generated :=
  union_success ⟨⟨Complex.I, mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic⟩, Subtype.ext Complex.I_sq⟩ _

lemma success [ChangeLaw] (s : k →+* ℂ) : Success s :=
  standard_success.1.smaller _ (s.codRestrict qbar (Folio.emb_mem s)) rfl

lemma ensemble_kummer (s : k →+* ℂ) : (perform s).Kummer :=
  perform_kummer s Ensemble.logs

end OAI.NumberTheory.Transcendence.MixedTate.MT
namespace OAI.NumberTheory.Transcendence.MixedTate
open MT Curves

theorem MTCurve.assemblyStep [Ensemble] [CurveTopo] [IteratedComparison] : MTCurve :=
  systems_curve _ standard_success.2

end OAI.NumberTheory.Transcendence.MixedTate
