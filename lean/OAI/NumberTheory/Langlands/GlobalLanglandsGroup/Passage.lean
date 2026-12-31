module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.IsWeilEpsilon.Weil
public import OAI.NumberTheory.Langlands.ContinuousRingEquivChar
import OAI.NumberTheory.Langlands.LocalChar.Iso
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.ParamRestriction

/-! Field isomorphisms and prolongations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]

structure Passage (K L : Type) [NontriviallyNormedField K] [NontriviallyNormedField L] where
  e : ContinuousRingEquiv K L
  f : ClosureHom K L
  eqn : f.base = e.toRingHom

namespace Passage

open Langlands

def of (e : ContinuousRingEquiv K L) : Passage K L :=
  ⟨e, .of e.toRingHom,rfl⟩

variable (p : Passage K L)

lemma base (x) : p.f.base x = p.e x := by rw [p.eqn]; rfl

lemma cont : Continuous p.f.base := by rw [p.eqn]; exact p.e.continuous

lemma onto : Function.Surjective p.f.base := by rw [p.eqn]; exact p.e.surjective

lemma inverse :
    ∃ q : Passage L K, q.e = p.e.symm ∧ q.f.comp p.f = .id _ ∧ p.f.comp q.f = .id _ := by
  let r := of p.e.symm
  obtain ⟨σ,h⟩ := (p.f.comp r.f).exists_auto (.id _) (by
    ext x; change p.f.base (p.e.symm x) = x
    rw [p.base,p.e.apply_symm_apply])
  let q : Passage L K := ⟨_,r.f.comp (.auto σ),r.eqn⟩
  have e : p.f.comp q.f = .id _ := h
  exact ⟨q,rfl,p.f.comp_left_cancel (by rw [← ClosureHom.comp_assoc,e];rfl),e⟩

variable [LocalFld K] [LocalFld L]

lemma trace (ψ : AddCharacter K) : Line.Trace ψ (ψ.transport p.e) p.f :=
  (Line.trace_iso p.cont p.onto).mpr fun _ => by rw [p.base]; simp

omit [LocalFld K] [LocalFld L] in
lemma norm (x : Lˣ) : p.f.base.normUnits x = p.e.symm.units x := by
  obtain ⟨a,rfl⟩ := p.e.units.surjective x
  rw [ContinuousRingEquiv.units_symm_units]
  apply Units.ext
  let := p.f.base.toAlgebra
  have dim : Module.finrank K L = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨p.f.base.injective,p.onto⟩
  change Algebra.norm K (p.e a) = _
  rw [← p.base]; change Algebra.norm K (algebraMap K L a) = _
  rw [Algebra.norm_algebraMap,dim,pow_one]

abbrev w := LocalWeil.map p.f p.cont

lemma left {q : Passage L K} (h : q.f.comp p.f = .id _) (x) : p.w (q.w x) = x := by
  rw [w,w,← LocalWeil.map_comp_apply]
  simp only [h, LocalWeil.map_id_apply]

lemma surj : Function.Surjective p.w := by
  obtain ⟨q,-,h,-⟩ := p.inverse
  exact fun x => ⟨_,p.left h x⟩

lemma ind_comp (P : Param (LocalWeil K)) : (P.comp p.w).ind p.w = P :=
  P.ind_comp_of_surjective (Line.good ..) p.surj

private lemma uLift (x : UDual (LocalWeil K)) :
    ∃ y : UDual (LocalWeil L), y.toParam = x.toParam.comp p.w := by
  have h := (x.toParam.simple_comp_of_denseRange p.w p.surj.denseRange).mpr (by simp)
  have u := (show x.toParam.Unitary by simp).comp p.w
  exact ⟨_,Param.toParam_irrep _ u h⟩

lemma uEquiv :
    ∃ e : UDual (LocalWeil K) ≃ UDual (LocalWeil L),
      ∀ x, (e x).toParam = x.toParam.comp p.w := by
  obtain ⟨q,-,h,h'⟩ := p.inverse
  choose f hf using p.uLift
  choose g hg using q.uLift
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · intro x
    rw [← UDual.toParam_inj,hg,hf]
    ext w; simp [p.left h]
  · intro y
    rw [← UDual.toParam_inj,hf,hg]
    ext w; simp [q.left h']

lemma tate [LocalTate] (e : ContinuousRingEquiv K L) (χ : LocalChar K)
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    (χ.transport e).epsilon (ψ.transport e) = χ.epsilon ψ := by
  have h : LocalChar.Iso e.toRingEquiv χ (χ.transport e) := ⟨e.continuous,fun x => by
    change χ x = (χ.transport e) (e.units x)
    simp⟩
  have g : χ.gamma ψ = (χ.transport e).gamma (ψ.transport e) :=
    LocalTate.gamma_eq_of_iso e.toRingEquiv e.continuous h.apply (fun x => by
      change ψ x = ψ.transport e (e x); simp) hψ
  rw [LocalChar.epsilon,LocalChar.epsilon,g,h.L,h.inv.L]

variable [LocalReciprocity]

lemma classGeom (x) : LocalWeil.classGeom K (p.w x) =
    p.e.symm.units (LocalWeil.classGeom L x) := by
  rw [w, LocalReciprocity.classGeom_map, p.norm]

lemma toParam (χ : LocalChar K) :
    (χ.transport p.e).toParam = χ.toParam.comp p.w := by
  ext x; simp [p.classGeom]

variable [IsUltrametricDist K] [IsUltrametricDist L]

lemma epsilon [LocalTate] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (h : IsWeilEpsilon ψ (weilEpsilon ψ)) (P : Param (LocalWeil K)) :
    weilEpsilon (ψ.transport p.e) (P.comp p.w) = weilEpsilon ψ P := by
  have d := h.induced p.f p.cont (p.trace ψ)
  rw [(isWeilEpsilon_of_exists ⟨_,d⟩).unique d]; dsimp only
  change weilEpsilon ψ ((P.comp p.w).ind p.w) * _ = _
  have u : Param.ind 1 p.w = 1 := p.ind_comp 1
  have z : weilEpsilon ψ 1 = (1 : LocalChar K).epsilon ψ := h.line 1
  rw [p.ind_comp,u,z,← tate p.e 1 hψ,LocalChar.transport_one,div_self',one_pow,mul_one]

end Passage
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
