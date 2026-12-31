module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Twist
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.SameJordan

/-!
# The field of all reference-label traces
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Langlands

open Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {X V W : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {σ τ : Gal(AlgClosure ℚ/E)}

def traces (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p) :
    Set (AlgClosure ℚ) :=
  {t | ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (f : ClosureHom F K) (V : FRep (QpBar p) (AbsGal K)), (X.galRes f).TensorGenerated V ∧
      ∃ v, (X.galRes f).BigGood v ∧ V.aFrobTrace v = ι t}

def dataField (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
    (E : IntermediateField ℚ (AlgClosure ℚ)) : IntermediateField ℚ (AlgClosure ℚ) :=
  E ⊔ IntermediateField.adjoin ℚ (traces X ι)

omit [NumberField F] in
theorem le_dataField : E ≤ dataField X ι E := le_sup_left

variable {D : IntermediateField ℚ (AlgClosure ℚ)} [TraceTheorem]

theorem dataField_finite (h : HY X ι E) : FiniteDimensional ℚ (dataField X ι E) := by
  obtain ⟨D,e,_,u⟩ := TraceTheorem.uniform h.ok h.recd.choose_spec
  have j : X.UniformJordanField ι D := u h.ok ((h.recd.choose_spec.traceField h.ok.2).sameTrace)
  have sub : dataField X ι E ≤ D := sup_le e (IntermediateField.adjoin_le_iff.mpr (by
    rintro t ⟨K,_,_,f,V,b,v,hv,ht⟩
    obtain ⟨s,hs,es⟩ := descent_aFrobTrace_of_roots ((j f b v hv).roots)
    rwa [ι.injective (ht.symm.trans es)]))
  exact .of_injective (IntermediateField.inclusion sub).toLinearMap
    (IntermediateField.inclusion sub).injective

theorem dataField_trace (h : HY X ι E) :
    X.UniformTraceField ι (dataField X ι E) := by
  intro K _ _ f V b
  obtain ⟨W,w⟩ := (h.res f).pair 1 b
  filter_upwards [w.trace, (h.res f).ok.eventually_bigGood.degreeOne] with v ht hv
  obtain ⟨t,ht,_⟩ := ht
  exact ⟨t,(le_sup_right (a := E)) (IntermediateField.subset_adjoin ℚ (traces X ι)
    ⟨K,_,_,f,V,b,v,hv,ht⟩),ht⟩


theorem agree_dataField (h : HY X ι E)
    (a : ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) (g : AbsGal K),
      Agree (X.galRes f) ι σ τ g) :
    ∀ x ∈ dataField X ι E, σ x = τ x := by
  let eq : IntermediateField ℚ (AlgClosure ℚ) := {
    (σ.toAlgHom.restrictScalars ℚ).equalizer (τ.toAlgHom.restrictScalars ℚ) with
    inv_mem' := by
      intro x (hx : σ x = τ x)
      change σ _ = τ _
      rw [map_inv₀,map_inv₀,hx]
  }
  change dataField X ι E ≤ eq
  refine sup_le ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
  · intro x hx
    exact (σ.commutes ⟨x,hx⟩).trans (τ.commutes _).symm
  rintro x ⟨K,_,_,f,V,b,v,hv,hx⟩
  have h' := h.res f
  obtain ⟨W,w⟩ := h'.pair σ b
  obtain ⟨Z,z⟩ := h'.pair τ b
  have hg : Good (X.galRes f) v.aFrob := ⟨v,hv,1,by simp⟩
  obtain ⟨s,s1,s2⟩ := w.read h' hg 1
  obtain ⟨t,t1,t2⟩ := z.read h' hg 1
  rw [pow_one] at s1 t1
  obtain rfl : x = s := ι.injective (hx.symm.trans s1)
  obtain rfl : x = t := ι.injective (hx.symm.trans t1)
  exact ι.injective (s2.symm.trans ((a f _ w z).trans t2))


/-- The field works for all other members. -/
theorem uniform_dataField (h : HY X ι E)
    {p' : ℕ} [Fact p'.Prime] {Y : FRep (QpBar p') (AbsGal F)}
    {ι' : AlgClosure ℚ →+* QpBar p'}
    (hy : Y.TraceOK) (s : X.SameTrace ι Y ι') :
    Y.UniformJordanField ι' (dataField X ι E) := by
  intro K _ _ f V b v hv j hj
  have h' := h.res f
  have y := hy.galRes f
  have r := h'.recd.choose_spec
  have t := s.galRes f h.ok.2 hy.2
  obtain ⟨U,u,t'⟩ := (LabelTheorem.compareLabels h'.ok y r t).back b
  have k := ((dataField_trace h f u).transfer t').sameTrace_of_agree hj
  have r' := RecognitionTheorem.transfer h'.ok y r t
  have t'' := (r'.traceField y.2).sameTrace_of_agree (j := j) (fun _ hx => hj _ (le_dataField hx))
  exact (LabelTheorem.compareLabels y y r' t'').jordan b b k v hv hv
