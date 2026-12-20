module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Hall
public import OAI.NumberTheory.RankCircuits.LT.Geo.Matches
import OAI.NumberTheory.RankCircuits.LT.Arch.Paint
import OAI.NumberTheory.RankCircuits.LT.Finite.Slot

/-!
# Nonsplit archimedean matching
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

open Prism Amp

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

lemma stage_lift {𝕜 : Type} [RCLike 𝕜] (v : Spot F none)
    (e : 𝕜 →+* v.F) (he : Continuous e) (a : Knob → Amp (GL2 𝕜))
    (ea : ∀ h, h.loc v = (a h).push (GL2.map e)) (l : List Knob) :
    (l.map (·.ade v)).prod = ((l.map a).prod.push (GL2.map e)).push v.place.postG := by
  change _ = pushHom _ v.place.continuous_postG (pushHom _ (GL2.continuous_map he) _)
  rw [map_list_prod, map_list_prod,List.map_map,List.map_map]
  simp_rw [Knob.ade,ea]; rfl

lemma conjugate {K : Type} [NormedField K]
    (e : K ≃+* ℂ) (he : Isometry e)
    (s : K →+* K) (hs : Continuous s) (ne : s ≠ RingHom.id K) (z : ℂ) :
    s (e.symm z) = e.symm (conj z) := by
  let f := (e : K →+* ℂ).comp (s.comp (e.symm : ℂ →+* K))
  have cf : Continuous f := he.continuous.comp (hs.comp (iso_symm he).continuous)
  rcases Complex.ringHom_eq_id_or_conj_of_continuous cf with eq | eq
  · exfalso
    refine ne (RingHom.ext fun x => e.injective ?_)
    have a : f (e x) = e x := by rw [eq]; rfl
    simpa [f] using a
  · apply e.injective
    rw [e.apply_symm_apply]
    change f z = _
    rw [eq]

public theorem match_nonsplit (t : Flight F E) (w : Spot E none) (v : Spot F none)
    (e : w.under t.i = v) (ns : ¬ t.Split v) (l : List Knob) :
    t.Matches (l.map (·.ade w)).prod (l.map (·.ade v)).prod := by
  obtain ⟨dw,dv,d⟩ : w.deg = 2 ∧ v.deg = 1 ∧ t.d = 2 := by
    have h := t.deg e
    rw [Flight.stretch, ite_eq_right ns] at h
    have := t.prime.two_le
    have := w.arch_cases
    rcases v.arch_cases with a|a <;> rw [a] at h <;> omega
  let j : ℂ →+* w.F := (w.cplx dw).symm
  have cj : Continuous j := (iso_symm (w.cplx_isometry dw)).continuous
  let i : ℝ →+* v.F := (v.real dv).symm
  have ci : Continuous i := (iso_symm (v.real_isometry dv)).continuous
  rw [stage_lift w j cj Knob.complex (fun h => h.loc_complex w dw),
    stage_lift v i ci Knob.real (fun h => h.loc_real v dv)]
  apply t.matches_nonsplit e ns
  have cls : Continuous (t.localJob e ns) := Spot.continuous_map _ _
  rw [push_push _ (GL2.continuous_map cj) (continuous_stamp _ _ cls),
    push_push _ (GL2.continuous_map ci)
      (by fun_prop)]

  let k := j.comp Complex.ofRealHom
  have ck : Continuous k := cj.comp Complex.continuous_ofReal
  have cp : Continuous (Prod.map k k) := by fun_prop
  have plus x : stamp (t.localJob e ns) t.d (GL2.map j x) = Prod.map k k (complexMark x) := by
    have ne : t.localJob e ns ≠ RingHom.id _ := by
      intro h
      have id : t.localσ e ns = 1 := RingEquiv.ext fun x => by rw [Flight.localσ_apply,h]; rfl
      have b := t.localσ_order e ns
      rw [id,orderOf_one,d] at b; contradiction
    have conj' z : t.localJob e ns (j z) = j (conj z) :=
      conjugate _ (w.cplx_isometry dw) _ cls ne z
    have mx : GL2.map (t.localJob e ns) (GL2.map j x) = GL2.map j (conjG x) := by
      ext <;> simp [conjG,conj']
    rw [d,stamp,bfold_succ',bfold_one,mx, ← map_mul, traceDet_map]
    exact Prod.ext (congrArg j (mark_trace x).symm) (congrArg j (mark_det x).symm)
  have minus x : traceDet (Spot.mapG t.i e (GL2.map i x)) = Prod.map k k (realMark x) := by
    have eq : (Spot.map t.i e).comp i = k := RingHom.ext fun y =>
      Rat.denseRange_cast.induction_on y
        (isClosed_eq (show Continuous _ from (Spot.continuous_map _ _).comp ci) ck)
        (fun _ => by simp)
    change traceDet (GL2.map ((Spot.map t.i e).comp i) x) = _
    rw [eq,traceDet_map]; rfl
  simp_rw [plus, minus]
  rw [← push_push _ complexMark_cont cp, ← push_push _ realMark_cont cp, match_color]

end Arch
end OAI.NumberTheory.RankCircuits.LT
