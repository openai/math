module

public import OAI.NumberTheory.Langlands.TraceAPI
public import OAI.NumberTheory.Langlands.FRep.Polynomial
import OAI.NumberTheory.Langlands.FRep.Twist
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# From constituents to tensor labels

P7 prop:labels-comparison, clearing duals by determinant twists.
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

lemma SameTrace.eval (h : X.SameTrace ι Y ι') (P : TensorPolynomial) :
    (P.eval X).SameTrace ι (P.eval Y) ι' := by
  induction P with
  | gen => exact h
  | one => exact sameTrace_one ..
  | add _ _ h₁ h₂ => exact h₁.prod h₂
  | mul _ _ h₁ h₂ => exact h₁.tensor h₂

lemma IntegralBound.eval (h : X.IntegralBound ι E β) (P : TensorPolynomial) :
    ∃ γ, (P.eval X).IntegralBound ι E γ := by
  have := h.finite
  induction P with
  | gen => exact ⟨_, h⟩
  | one => exact ⟨_, integralBound_one ..⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨γ, a⟩ := h₁
    obtain ⟨γ', b⟩ := h₂
    exact ⟨max γ γ', (a.mono (le_max_left ..)).prod (b.mono (le_max_right ..))⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨_, a⟩ := h₁
    obtain ⟨_, b⟩ := h₂
    exact ⟨_, a.tensor b⟩

namespace Recognized

variable [RecognitionTheorem]

private lemma eval (h : X.Recognized ι E β) (hx : X.TensorOK) (P : TensorPolynomial) :
    ∃ γ, (P.eval X).Recognized ι E γ := by
  obtain ⟨γ, a⟩ := (h.integralBound (hx.ok .self).2).eval P
  exact ⟨γ, RecognitionTheorem.arithmetic (hx.ok (P.tensorGenerated_eval X)) a.arithmeticBound⟩

section Rational

variable [ConstituentFieldTheorem]

lemma polynomialGenerated (h : X.Recognized ι E β) (hx : X.TensorOK)
    (hV : X.PolynomialGenerated V) :
    ∃ D γ, E ≤ D ∧ V.Recognized ι D γ := by
  have hv := hx.ok hV.tensorGenerated
  obtain ⟨P, hs⟩ := hV
  obtain ⟨γ, b⟩ := h.eval hx P
  obtain ⟨D, hh⟩ := ConstituentFieldTheorem.integralBound
    (hx.ok (P.tensorGenerated_eval X)) b hs
  have := h.finite
  have := hh.finite
  exact ⟨E ⊔ D, γ, le_sup_left,
    (RecognitionTheorem.arithmetic hv hh.arithmeticBound).extend le_sup_right⟩

lemma tensorField (h : X.Recognized ι E β) (hx : X.TensorOK) (hV : X.TensorGenerated V) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ D ∧ V.TraceField ι D := by
  obtain ⟨n, hp⟩ := hV.clear
  obtain ⟨D, γ, he, hr⟩ := h.polynomialGenerated hx hp
  have hf := hr.traceField (hx.ok hp.tensorGenerated).2
  have hl := ((h.traceField_det (hx.ok .self).2).extend he).pow n
  exact ⟨D, hr.finite, (traceField_twist_iff hl).mp hf⟩

lemma tensorJordan (h : X.Recognized ι E β) (hx : X.TensorOK) (hy : Y.TensorOK)
    (ht : X.SameTrace ι Y ι') {W : FRep (QpBar p') (AbsGal F)}
    (hV : X.TensorGenerated V) (hW : Y.TensorGenerated W) (hVW : V.SameTrace ι W ι') :
    V.dim = W.dim ∧ ∀ v, X.BigGood v → Y.BigGood v →
      SameJordan ι ι' (V.ρ v.aFrob) (W.ρ v.aFrob) := by
  have pair := RecognitionTheorem.pair (hx.ok .self) (hy.ok .self) h ht
  obtain ⟨n, hp⟩ := hV.clear
  obtain ⟨D, γ, _, hr⟩ := h.polynomialGenerated hx hp
  have tw := hVW.twist
    ((pair.sameTrace_det (hx.ok .self).2 (hy.ok .self).2).pow n)
  have v' := hp.tensorGenerated
  have w' := hW.twist (TensorGenerated.self.det.pow n)
  have pair' := RecognitionTheorem.pair (hx.ok v') (hy.ok w') hr tw
  refine ⟨by simpa using pair'.dim, fun v hv hv' => ?_⟩
  have sj := pair'.jordan v (hv.tensorGenerated v') (hv'.tensorGenerated w')
  obtain ⟨t, e, e'⟩ := det_of_roots (pair.roots hv hv')
  exact (sameJordan_twist_iff ⟨t ^ n, by simp [e, e']⟩).mp sj

end Rational

variable [ConstituentTheorem]

private lemma simple (h : X.Recognized ι E β) (hx : X.TensorOK) (hy : Y.TensorOK)
    (ht : X.SameTrace ι Y ι') (hV : X.TensorGenerated V) (hs : V.Simple) :
    ∃ W, Y.TensorGenerated W ∧ V.SameTrace ι W ι' := by
  obtain ⟨n, P, hp⟩ := hV.clear
  obtain ⟨γ, hr⟩ := h.eval hx P
  obtain ⟨W, _, hw, ht'⟩ := ConstituentTheorem.compareConstituents
    (hx.ok (P.tensorGenerated_eval X)) (hy.ok (P.tensorGenerated_eval Y)) hr (ht.eval P)
    (hs.twist _) hp
  have gw := (P.tensorGenerated_eval Y).isSubquotient hw
  have pair := RecognitionTheorem.pair (hx.ok .self) (hy.ok .self) h ht
  have det := (pair.sameTrace_det (hx.ok .self).2 (hy.ok .self).2).pow n
  exact ⟨_, gw.twist (TensorGenerated.self.det.pow n).inv,
    by simpa using ht'.twist det.inv⟩

private lemma forth (h : X.Recognized ι E β) (hx : X.TensorOK) (hy : Y.TensorOK)
    (ht : X.SameTrace ι Y ι') (hV : X.TensorGenerated V) :
    ∃ W, Y.TensorGenerated W ∧ V.SameTrace ι W ι' := by
  have hs := (hx.ok hV).3
  revert hV
  refine hs.induction (P := fun V => X.TensorGenerated V →
    ∃ W, Y.TensorGenerated W ∧ V.SameTrace ι W ι') ?_ ?_ ?_
  · intro _ _ e ih hv
    obtain ⟨W, hw, ht⟩ := ih (hv.iso e.symm)
    exact ⟨W, hw, ht.congr e (.refl _)⟩
  · exact fun _ => ⟨0, .zero, sameTrace_zero ..⟩
  · intro _ _ hs _ ih hv
    obtain ⟨ha, hb⟩ := tensorGenerated_prod_iff.mp hv
    obtain ⟨_, hu, htu⟩ := h.simple hx hy ht ha hs
    obtain ⟨_, hw, htw⟩ := ih hb
    exact ⟨_, hu.prod hw, htu.prod htw⟩

lemma jordanMatch (h : X.Recognized ι E β) (hx : X.TensorOK) (hy : Y.TensorOK)
    (ht : X.SameTrace ι Y ι') : X.JordanMatch ι Y ι' where
  left := hx
  right := hy
  sameTrace := ht
  forth := h.forth hx hy ht
  back hw :=
    let h' := RecognitionTheorem.transfer (hx.ok .self) (hy.ok .self) h ht
    let ⟨V, hv, ht'⟩ := h'.forth hy hx ht.symm hw
    ⟨V, hv, ht'.symm⟩
  dim hv hw ht' := (h.tensorJordan hx hy ht hv hw ht').1
  roots hv hw ht' := by
    filter_upwards [(hx.ok .self).eventually_bigGood, (hy.ok .self).eventually_bigGood] with v a b
    exact ((h.tensorJordan hx hy ht hv hw ht').2 v a b).roots
  jordan hv hw ht' := (h.tensorJordan hx hy ht hv hw ht').2

end Recognized

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.WeightMonodromy

theorem label_of_constituents [RecognitionTheorem] [ConstituentTheorem]
    (tensorOK : ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)}, X.TraceOK → X.TensorOK) : LabelTheorem where
  field hx h _ hv := h.tensorField (tensorOK hx) hv
  compareLabels hx hy h ht := h.jordanMatch (tensorOK hx) (tensorOK hy) ht

end OAI.NumberTheory.Langlands.WeightMonodromy
