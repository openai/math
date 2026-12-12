module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.RAbelian
import OAI.NumberTheory.Transcendence.MixedTate.AV.RHom

/-! Soundness and completeness of 1-motive realizations. -/

public section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry AGp Groups

variable [ExpTheory] [UVETheory]

lemma AGp.AbVar.exists_basis {A : AGp (Sp qbar)} (h : A.AbVar)
    {n : Type} [Fintype n] (m : A.Mark qbarPt n) {E : A.VecExt} (he : E.Universal) :
    Nonempty (Module.Basis n qbar E.total.ratLie) := by
  refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofFinrankEq _ _ ?_)⟩
  change E.total.dim = _
  rw [he.dim_av h qbarPt, ← h.finrank_latticeQ_dim qbarPt, ← m.rat.finrank_eq,
    Module.finrank_pi, Module.finrank_pi]

variable [DeligneForOne]

lemma AGp.AbVar.realizationGood_direct {A : AGp (Sp qbar)} (h : A.AbVar) :
    A.RealizationGood where
  exists_frame n _ hn := by
    let b : Module.Basis n ℚ (A.latticeQ qbarPt) := .ofEquivFun
      (LinearEquiv.ofFinrankEq _ _ (by rw [h.finrank_latticeQ_dim, Module.finrank_pi, hn]))
    obtain ⟨E,he⟩ := h.exists_universal qbarPt
    exact ⟨⟨h,E,he,h.markQ b,(h.exists_basis (h.markQ b) he).some⟩⟩
  complete := h.exists_basis
  model f := by
    simpa only [f.model_one_iff] using f.one.existsUnique_model
  mhs e := by
    simpa only [Frame.W_one, Frame.F_one] using e.one.mhs_spec
  iso e _ _ e' := by
    simpa only [Frame.change_one] using e.one.isHom_change_direct e'.one
  one e := e.one.isOneMotivic
  rotation h := h.t_formula

theorem RealizationTheory.assemblyStep : RealizationTheory where
  oneMotive := OneMotive.realizationGood_direct
  abelian := AGp.AbVar.realizationGood_direct

end OAI.NumberTheory.Transcendence
