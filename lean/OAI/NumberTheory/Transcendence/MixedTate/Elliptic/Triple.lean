module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Independence
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint

/-! # Non-CM elliptic planes: adjoining the Tate line -/

open Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open Groups

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

private lemma mt_map {X : HSys m} {Y : HSys n}
    {g : GL m ℂ →* GL n ℂ} (hg : Regular g) (he : EquivariantOver ℚ g)
    (ht : ∀ t, g (X.T t) = Y.T t) :
    (X.mt id).map g = Y.mt id := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine X.mt_minimal id ((Y.zClosed_mt id).comap hg) ((Y.definedOver_mt id).comap he) ?_
    intro t
    change g (X.T t) ∈ Y.mt id
    rw [ht]
    exact Y.T_mem_mt id t
  · refine Y.mt_minimal id ((X.zClosed_mt id).map hg) ((X.definedOver_mt id).map he) ?_
    exact fun t => ⟨_, X.T_mem_mt id t, ht t⟩

private noncomputable def graphDet : GL n ℂ →* GL (n ⊕ Unit) ℂ :=
  glSum.comp ((MonoidHom.id _).prod
    ((gl1 (R := ℂ)).symm.toMonoidHom.comp (GeneralLinearGroup.det (n := n) (R := ℂ))))

private lemma graph_reg : Regular (graphDet (n := n)) :=
  regular_glSum.comp (regular_id.prodMk (regular_gl1_symm.comp regular_id.gl_det))

private lemma graph_equiv : EquivariantOver ℚ (graphDet (n := n)) := by
  intro σ _ g
  change twist σ (glSum (g, gl1.symm g.det)) =
    glSum (twist σ g, gl1.symm (twist σ g).det)
  have e : twist σ (gl1.symm g.det) = gl1.symm (twist σ g).det := by
    ext
    exact twist_matrix_det σ g.val
  rw [twist_glSum,e]

public lemma TripleTheory.assemblyStep [Plane.Theory] [PlaneBridge] [NormalTheory] :
    TripleTheory where
  realizes := PlaneBridge.realizes
  mt hA hn X h := by
    have mt := mt_full hA hn h
    have ht (t) : graphDet (X.T t) = (X.sum hTate).T t := by
      change glSum (X.T t, gl1.symm (X.T t).det) = _
      rw [PlaneBridge.torus hA X h t, gl1.symm_apply_apply]
      rfl
    refine ⟨mt,?_⟩
    rw [← mt_map graph_reg graph_equiv ht, mt, ← MonoidHom.range_eq_map]
    rfl
  triple hA hn _ h τ e :=
    (NormalTheory.normal hA hn τ e).some.triple h

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
