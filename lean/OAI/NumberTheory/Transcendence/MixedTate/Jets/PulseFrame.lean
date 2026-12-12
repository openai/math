module

public import OAI.NumberTheory.Transcendence.Geo.Theta.Realize
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.PulseCriterion
public import OAI.NumberTheory.Transcendence.MixedTate.AV.RAPI
public import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtExp
import OAI.NumberTheory.Transcendence.MixedTate.AV.FieldDescent

/-! # Specially framed abelian variety for theta interpolation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse

open AlgebraicGeometry CategoryTheory Filter Topology
open Exponential.Siegel Theta AGp Matrix Groups Module
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {P : Power g} {τ : Mat g}


structure Pack (P : Power g) (τ : Mat g) where
  r : P.Realization τ qc
  f : r.A.Frame (Idx g)
  hmark : f.mark = r.mark
  li : LinearIndependent ℂ (fun i => f.E.p.d qc (extendBasis qc f.D (.inr i)))
  X : HSys (Idx g)
  model : f.Model X

namespace Pack

lemma create [RealizationTheory] (r : P.Realization τ qc) : Nonempty (Pack P τ) := by
  obtain ⟨f,hf⟩ := r.av.exists_frame_mark r.mark
  let b := extendBasis qc f.D
  obtain ⟨κ,a,inj,m,h⟩ := exists_linearIndependent' ℂ (f.E.p.d qc ∘ b)
  rw [Set.range_comp (g := f.E.p.d qc), ← Submodule.map_span,
      b.span_eq,Submodule.map_top, LinearMap.range_eq_top.mpr (f.E.seq.surj_d qc)] at m
  let c := (Pi.basisFun ℂ (Fin g)).map (r.mark.lie r.good.siegel r.eq)
  let e := c.indexEquiv (Basis.mk h m.ge)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Sum.inr (a ∘ e)
    Sum.inr_injective (inj.comp e.injective)
  let f' := {f with D := f.D.reindex σ.symm}
  obtain ⟨X,hX⟩ := f'.exists_model.exists
  refine ⟨r,f',hf,?_,X,hX⟩
  convert! (h.comp e e.injective) using 1
  funext i
  simp [f',extendBasis_apply,b,hσ]


variable (t : Pack P τ)
abbrev E := t.f.E
abbrev total := t.E.total
abbrev L := t.r.mark.lie t.r.good.siegel t.r.eq

def lift : Betti g ≃ₗ[ℂ] t.total.Lie qc :=
  (Matrix.toLinearEquiv' t.X.P.val (Units.invertible _)).trans t.f.dr

lemma projMk (v) : t.E.p.d qc (t.lift v) = t.r.mark.period v :=
  (t.model.proj v).trans (by rw [t.hmark])

lemma proj (v) : t.E.p.d qc (t.lift v) = t.L (zone τ v) :=
  (t.projMk v).trans (Mark.lie_W ..).symm

lemma lift_inv (v) : t.lift ((t.X.P⁻¹).val *ᵥ v) = t.f.dr v := by
  change t.f.dr (t.X.P.val *ᵥ _) = _
  rw [mulVec_mulVec,Units.mul_inv,one_mulVec]

lemma transverse_ok : transverse τ t.X.P := by
  intro z hz
  have h := t.proj ((t.X.P⁻¹).val *ᵥ side g z)
  rw [hz,map_zero,t.lift_inv,Frame.dr,Basis.equivFun_symm_apply,Fintype.sum_sum_type] at h
  change t.E.p.d qc ((∑ _, (0 : ℂ) • _) + ∑ i, z i • _) = 0 at h
  simp only [zero_smul,Finset.sum_const_zero,zero_add,map_sum,map_smul] at h
  exact funext (Fintype.linearIndependent_iff.mp t.li z h)

abbrev dir (k : Idx g) := (t.X.P⁻¹).val *ᵥ Pi.single k 1

lemma lift_dir (k) : t.lift (t.dir k) = t.total.extend qc (t.f.D k) := by
  rw [dir,t.lift_inv,Frame.dr]
  simp [extendBasis_apply]

def pt : Betti g →+ t.total.pt qc :=
  (t.total.exp qc).comp t.lift.toLinearMap.toAddMonoidHom

lemma lift_rat (q : Rational g) : t.lift (castQ q) ∈ t.total.latticeQ qc := t.model.mem q

lemma pt_rat (q : Rational g) : ∃ y, t.total.ratMap qc y = t.pt (castQ q) := by
  obtain ⟨n,hn,h⟩ := mem_latticeQ.mp (t.lift_rat q)
  rw [mem_lattice,map_nsmul] at h
  have : NeZero n := ⟨hn.ne'⟩
  apply exists_map_of_division (n := n) qc.toRingHom _ _ 0
  · rw [map_zero]; exact h

variable [ExpTheory]

lemma pt_int (v : Integral g) : t.pt (castZ v) = 0 := by
  change t.lift (castZ v) ∈ t.total.lattice qc
  have h : t.lift (castZ v) ∈ t.total.latticeQ qc := by
    rw [show castZ v = castQ (fun i => (v i : ℚ)) by ext; simp [castZ,castQ]]
    exact t.lift_rat _
  let w := t.r.mark.int t.r.integral v
  let w' := t.E.liftZ qc w
  suffices e : (⟨_,h⟩ : t.total.latticeQ qc) =
      ⟨w'.val,lattice_le_latticeQ w'.property⟩ by
    rw [show t.lift (castZ v) = w'.val from Subtype.ext_iff.mp e]
    exact w'.property
  refine (t.E.bijective_dQ qc).injective (Subtype.ext ?_)
  change t.E.p.d qc (t.lift _) = t.E.p.d qc (t.E.liftZ qc w)
  rw [t.projMk,VecExt.d_liftZ]
  exact t.r.mark.period_int _ _

abbrev base := t.E.p.alg.hom
abbrev projMap := t.base ≫ t.r.f

lemma rep (v) : PSpace.Rep (t.projMap.pt (t.pt v).val) (fun i => F τ i v) := by
  rw [projMap,Scheme.pt.pt_comp,base,alg_val]
  change PSpace.Rep (t.r.f.pt (t.E.p.pt qc (t.total.exp qc (t.lift v))).val) _
  rw [pt_exp,t.proj]
  exact t.r.rep _

def eval (z : t.total.alg.X.Raw) (v) := (t.pt v).val.eval z

lemma analyticAt_eval (z : t.total.alg.X.Raw) {v}
    (hz : t.total.alg.X.RegAt (t.pt v).val.support z) :
    AnalyticAt ℂ (t.eval z) v :=
  (analyticAt_exp (t.lift v) _ hz).comp (t.lift.toContinuousLinearEquiv.analyticAt v)

omit [ExpTheory] in
private lemma qc_mem (x : qbar) : qc.toRingHom x ∈ qbar := by
  rw [qc, Sp.toRingHom_pt]; exact x.property

lemma compatible_eval (k) (z : t.total.alg.X.Raw)
    (hz : t.total.alg.X.RegAt (t.pt 0).val.support z) :
    Compatible (t.dir k) (t.eval z) := by
  refine .of_arithmetic (t.analyticAt_eval _ hz).differentiableAt (.of_forall ?_) ?_
  · rintro _ ⟨q,rfl⟩
    obtain ⟨y,hy⟩ := t.pt_rat q
    rw [eval,← hy,val_ratMap,Scheme.pt.eval_map]
    exact qc_mem _
  · have h := (hasFDerivAt_exp (t.lift 0) _ hz).comp (f := t.lift)
      0 t.lift.toContinuousLinearEquiv.hasFDerivAt
    change HasFDerivAt (t.eval z) _ _ at h
    rw [h.fderiv, map_zero,map_zero,derivRaw_zero]
    change (t.lift (t.dir k)).tan.raw z ∈ qbar
    rw [t.lift_dir,extend_raw]
    exact qc_mem _

end Pack
end OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse
