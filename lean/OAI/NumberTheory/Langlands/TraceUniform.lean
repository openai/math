module

public import OAI.NumberTheory.Langlands.Endpoint
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.SameJordan

/-!
# Uniform Jordan rationality, and assembly of sparse families
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

open WeightMonodromy

omit [NumberField F] in
lemma UniformTraceField.extend {D : IntermediateField ℚ (AlgClosure ℚ)}
    (h : X.UniformTraceField ι E) (he : E ≤ D) :
    X.UniformTraceField ι D :=
  fun f _ hv => (h f hv).extend he

section

variable [LabelTheorem]

lemma Recognized.label_jordan (h : X.Recognized ι E β) (hx : X.TraceOK)
    {D : IntermediateField ℚ (AlgClosure ℚ)} (tx : X.TraceField ι D)
    (hv : X.TensorGenerated V) (tv : V.TraceField ι D) {v : FinPlace F} (good : X.BigGood v) :
    JordanOver ι D (V.ρ v.aFrob) :=
  fun _ hj => (LabelTheorem.compareLabels hx hx h (tx.sameTrace_of_agree hj)).jordan hv hv
    (tv.sameTrace_of_agree hj) v good good

lemma UniformTraceField.jordan {D : IntermediateField ℚ (AlgClosure ℚ)}
    (h : X.UniformTraceField ι D) (hx : X.TraceOK) (hr : X.Recognized ι E β) :
    X.UniformJordanField ι D := by
  intro K _ _ f V hv v good
  exact (RecognitionTheorem.galRes hx hr f).label_jordan (hx.galRes f) (h f .self) hv (h f hv) good

lemma UniformTraceField.transfer {D : IntermediateField ℚ (AlgClosure ℚ)}
    (h : X.UniformTraceField ι D) (hx : X.TraceOK) (hy : Y.TraceOK)
    (hr : X.Recognized ι E β) (ht : X.SameTrace ι Y ι') :
    Y.UniformTraceField ι' D := by
  intro K _ _ f W hw
  obtain ⟨V, hv, ht'⟩ := (LabelTheorem.compareLabels (hx.galRes f) (hy.galRes f)
    (RecognitionTheorem.galRes hx hr f) (ht.galRes f hx.2 hy.2)).back hw
  exact (h f hv).transfer ht'

end

lemma Recognized.uniform_trace [LabelTheorem] [UniformFieldTheorem] (h : X.Recognized ι E β)
    (hx : X.TraceOK) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), E ≤ D ∧ FiniteDimensional ℚ D ∧
      X.UniformTraceField ι D := by
  obtain ⟨D, hD, hd⟩ := UniformFieldTheorem.uniform (ι := ι) hx
    (fun f => LabelTheorem.field (hx.galRes f) (RecognitionTheorem.galRes hx h f))
  have := h.finite
  exact ⟨E ⊔ D, le_sup_left, inferInstance, hd.extend le_sup_right⟩

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

theorem trace_of_uniform [LabelTheorem] [UniformFieldTheorem] : TraceTheorem where
  uniform hx h := by
    obtain ⟨D, he, fd, hd⟩ := h.uniform_trace hx
    exact ⟨D, he, fd, fun hy ht =>
      UniformTraceField.jordan (hd.transfer hx hy h ht) hy (RecognitionTheorem.transfer hx hy h ht)⟩

section

variable [RecognitionTheorem]
variable {F : Type} [Field F] [NumberField F] {a b : TraceMember F}
  {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

theorem Tested.sameTrace (h : Tested a b) (hr : a.X.Recognized a.ι E β) :
    a.X.SameTrace a.ι b.X b.ι :=
  h.elim id fun hs => (RecognitionTheorem.compare a.ok b.ok hr hs).sameTrace a.ok.2 b.ok.2

theorem Tested.recognized (h : Tested a b) (hr : a.X.Recognized a.ι E β) :
    b.X.Recognized b.ι E β :=
  RecognitionTheorem.transfer a.ok b.ok hr (h.sameTrace hr)

theorem recognized_reference
    (h : a.X.ArithmeticBound a.ι E β ∨ a.X.SparseArithmeticBound a.ι E β) :
    a.X.Recognized a.ι E β :=
  h.elim (RecognitionTheorem.arithmetic a.ok) (RecognitionTheorem.sparse a.ok)

end

theorem traceIndependence_of_trace [TraceTheorem]
    (full : ∀ {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'},
      X.TensorMatch ι Y ι' → X.FullMatch ι Y ι') : TraceIndependence := by
  intro F _ _ a E β h
  have hr := recognized_reference h
  obtain ⟨D, he, hD, hd⟩ := TraceTheorem.uniform a.ok hr
  refine ⟨.inl (hr.traceField a.ok.2).sameTrace, D, he, hD, ?_⟩
  intro b hb
  have hr' := hb.recognized hr
  refine ⟨hr', fun _ => hr'.coeff, hd b.ok (hb.sameTrace hr), ?_⟩
  intro c hc K _ _ f
  have ht := (hb.sameTrace hr).symm.trans (hc.sameTrace hr)
  have hj := LabelTheorem.compareLabels (b.ok.galRes f) (c.ok.galRes f)
    (RecognitionTheorem.galRes b.ok hr' f) (ht.galRes f b.ok.2 c.ok.2)
  exact ⟨full hj.toTensorMatch, hj⟩

end OAI.NumberTheory.Langlands.WeightMonodromy
