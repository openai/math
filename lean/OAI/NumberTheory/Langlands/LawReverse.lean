module
public import OAI.NumberTheory.Langlands.WireSquare.ModelTI
public import OAI.NumberTheory.Langlands.ChangeCoeff
public import OAI.NumberTheory.Langlands.EquivExact

/-! Cancellation for coefficient change using wire squares. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Law

variable {A B C : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
  [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  {j : TFun A B} {k : TFun B C}

omit [TensorMeasured C] in
theorem TFun.HC.of_seq [PortCriterion] [Calc]
    (h : (j.seq k).HC) (hj : j.External) : k.HC := by
  intro D S L l
  have l' := l.pullCoeff hj
  rw [(isBalanced_iff ..).mp l.balanced] at l'
  exact h.internalize l.realizable.respectsSplit ⟨l'.realizable,l'.balanced⟩

namespace WireSquare

@[instance_reducible]
def base (j : TFun A B) (h : j.Scales 1) :
    WireSquare (.id A) j where
  emb := j
  scales := h
  iso := (TI.refl j).copyEnds (TFun.id_seq _).symm rfl

theorem base_cut (h : j.Scales 1) {X} (p : Sb X) :
    (base j h).cut p = j.sub p := by
  rw [cut_apply]
  exact Mor.aid_push ..

variable [HasWireExtensions.{0}]

theorem reverse (d : j.SubquotDense) (h : j.Scales 1)
    (surj : (base j h).cut.Surjective) :
    ∃ s : WireSquare j (.id A), s.emb.External ∧
      Nonempty (TI (s.emb.seq j) (.id B)) := by
  obtain ⟨s,hs⟩ := exists_cut d ((base j h).cut.inv surj)
  obtain ⟨i,_⟩ := exists_ti d (s := s.seq (base j h)) (t := .refl j) (by simp [hs])
  exact ⟨s, ((TFun.external_id _).iso i.symm.toAI).of_seq h,⟨i⟩⟩

theorem reverse_equiv (e : j.IsEquiv) (h : j.Scales 1) :
    ∃ s : WireSquare j (.id A), s.emb.External ∧ Nonempty (TI (s.emb.seq j) (.id B)) := by
  apply reverse _ h
  · intro X q
    obtain ⟨p,rfl⟩ := e.sub_surjective q
    exact ⟨p, base_cut ..⟩
  · intro Y
    obtain ⟨X,⟨i⟩⟩ := e.essSurj Y
    exact ⟨X,_, aid _,i.hom, (IsoA.refl _).hom_monic,i.hom_epic⟩

end WireSquare

variable [HasWireExtensions.{0}]

theorem TFun.external_equiv (e : j.IsEquiv) (h : j.Scales 1) : j.External := by
  obtain ⟨s,_⟩ := WireSquare.reverse_equiv e h
  exact ((TFun.external_id _).iso s.iso.symm.toAI).of_seq s.scales

omit [TensorMeasured C] in
theorem WireSquare.external_base [PortCriterion] {w : TFun A C}
    (d : j.SubquotDense) (h : j.Scales 1)
    (surj : (WireSquare.base j h).cut.Surjective) (s : WireSquare j w) (hw : w.External) :
    s.emb.External := by
  obtain ⟨_,ha,⟨i⟩⟩ := WireSquare.reverse d h surj
  have e := ha.seq (hw.iso s.iso.symm.toAI)
  rw [← TFun.seq_assoc] at e
  exact TFun.id_seq s.emb ▸ e.iso (i.post s.emb).toAI

end OAI.NumberTheory.Langlands
