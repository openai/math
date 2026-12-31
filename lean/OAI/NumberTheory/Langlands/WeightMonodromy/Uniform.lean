module

public import OAI.NumberTheory.Langlands.FRep.Pieces
public import OAI.NumberTheory.Langlands.FRep.Inertia
public import OAI.NumberTheory.Langlands.ComparisonAPI
public import OAI.NumberTheory.Langlands.FRep.ArithmeticMatch
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.TraceRestriction

/-!
# One WD model field
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

variable [PeriodRings] [LocalWDData]

open _root_.Filter

/-- Consequences of geometric operations and WD functoriality on
a geometric representation. -/
structure WDAux {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) : Prop where
  sums (v : FinPlace F) : X.WDSums v
  withTate : X.withTate.Geometric
  unram : ∀ᶠ v in cofinite, (X.wd v).r.inertiaIndex = 1
  galRes {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) :
    (X.galRes f).Geometric
  res_dvd {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) (v : FinPlace K) :
    ∃ w, ((X.galRes f).wd v).r.inertiaIndex ∣ (X.wd w).r.inertiaIndex
  label {V} : X.TensorGenerated V → V.Geometric
  tensor_dvd {V} (v : FinPlace F) :
    X.TensorGenerated V → (V.wd v).r.inertiaIndex ∣ (X.wd v).r.inertiaIndex

def WDAuxiliary : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}, X.Geometric → WDAux X

variable (aux : WDAuxiliary)
include aux

lemma WDAuxiliary.bound {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hx : X.Geometric) :
    ∃ n, ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K)
      (v : FinPlace K) {V}, (X.galRes f).TensorGenerated V → (V.wd v).r.inertiaIndex ≤ n := by
  have a := aux hx
  let idx (w) := (X.wd w).r.inertiaIndex
  have fin : Set.Finite {w | idx w ≠ 1} := a.unram
  obtain ⟨n, hn⟩ := (fin.image idx).bddAbove
  refine ⟨max n 1, ?_⟩
  intro K _ _ f v V hv
  obtain ⟨w, hw⟩ := a.res_dvd f v
  have hd := (aux (a.galRes f)).tensor_dvd v hv
  refine (Nat.le_of_dvd (X.wd w).openKer.inertiaIndex_pos (hd.trans hw)).trans ?_
  by_cases hw : idx w = 1
  · exact hw.trans_le (le_max_right ..)
  · exact (hn ⟨w, hw, rfl⟩).trans (le_max_left ..)

def PureSimple : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}, X.Geometric → X.Simple → ∀ v, ∃ w, (X.wd v).Pure w

theorem uniform_proof [TraceTheorem] [GeometricArithmetic] [ExactComparison]
    [BoundedInertiaDescent] (pure : PureSimple) : UniformModels where
  field := by
    intro F _ _ p _ X ι hx sx
    have ok : X.TraceOK := ⟨hx.isContinuous, hx.finitelyRamified, sx⟩
    have ar := GeometricArithmetic.arithmetic hx sx ι
    obtain ⟨E, fd, rat⟩ := ar.uniform ok
    have g := (aux hx).withTate
    obtain ⟨n, small⟩ := aux.bound g
    obtain ⟨D, _, fdD, desc⟩ := BoundedInertiaDescent.extension E n
    refine ⟨D, fdD, ?_⟩
    intro K _ _ f V hv v
    rw [← X.galRes_withTate] at hv
    have r := aux ((aux g).galRes f)
    have labels := (ar.withTate.galRes g.finitelyRamified f).tensorOK (ok.withTate.galRes f)
    refine ((aux (r.label hv)).sums v).defined (labels.ok hv).semisimple ?_
    intro A e s
    have ha := hv.sub e
    have ga := r.label ha
    obtain ⟨w, hw⟩ := pure ga s v
    exact desc hw (small f v ha)
      (ExactComparison.rational ga (labels.ok ha).semisimple (rat f ha) v)

end OAI.NumberTheory.Langlands.WeightMonodromy
