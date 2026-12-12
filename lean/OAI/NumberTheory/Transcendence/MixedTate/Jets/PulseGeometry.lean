module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.PulsePole
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.PulseSpec
import OAI.NumberTheory.Transcendence.MixedTate.AV.Sections
import OAI.NumberTheory.Transcendence.MixedTate.AV.AffineTorsor
import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

/-! # Geometry and theta jets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse

open AlgebraicGeometry CategoryTheory Filter Topology
open Exponential.Siegel Theta AGp Matrix Groups Module
open scoped Matrix.Norms.Elementwise

variable {g : ℕ} {P : Power g} {τ : Mat g}


private lemma fiber {S : Scheme.{0}} [IsLocallyNoetherian S] {s : S.pt ℂ}
    {A : AGp S} (E : A.VecExt) {I : Type} (c : E.ker.VectorCoords I)
    {U : A.alg.X.Opens} (h : IsAffineOpen U) (i : I) :
    let V := E.p.alg.hom ⁻¹ᵁ U
    ∃ z : E.total.alg.X.Raw, E.total.alg.X.RegOn V z ∧
      ∀ x y : E.total.pt s, x.val.support ∈ V → y.val.support ∈ V →
      ∀ a, y = x + E.i.pt s a → y.val.eval z = x.val.eval z + c.val a i := by
  intro V
  have : IsAffine (A.alg.openSub U).X := h
  obtain ⟨σ,w⟩ := E.exists_lift_affine (A.alg.openImm U)
  let j := E.total.alg.openImm V
  let F := E.seq.fiberCoord w
  obtain ⟨z,hz⟩ := j.hom.rawMap_surjective (F.hom.rawMap (c.raw i))
  refine ⟨z,fun x hx => ?_,?_⟩
  · apply (j.hom.regAt_rawMap_iff ⟨x,hx⟩ z).mp
    rw [hz]
    exact (c.regAt_raw i _).map _
  have rep (x : E.total.pt s) (hx : x.val.support ∈ V) :
      ∃ q b, E.total.run σ q + E.i.pt s b = x ∧
        (A.alg.openImm U).pt q = A.rawEquiv s (E.p.pt s x) ∧
        x.val.eval z = c.val b i := by
    obtain ⟨k,hk⟩ := (SFT.mem_range_openImm V (E.total.rawEquiv s x)).mpr hx
    have ex : E.total.run j k = x := (E.total.rawEquiv s).symm_apply_eq.mpr hk
    refine ⟨_,E.ker.run F k,(E.seq.add_fiberCoord w k).trans ex,?_,?_⟩
    · rw [← SFT.pt_comp, SFT.Hom.openSub_imm, SFT.pt_comp, hk, alg_pt, Equiv.symm_apply_apply]
    · rw [← ex,val_run,Scheme.pt.eval_pt,hz,
          ← c.eval_raw,val_run,Scheme.pt.eval_pt]
  intro x y hx hy a eq
  obtain ⟨q,b,ex,ep,ee⟩ := rep x hx
  obtain ⟨q',b',ey,ep',ee'⟩ := rep y hy
  obtain rfl : q = q' := (A.alg.openImm U).injective_pt (by
    rw [ep,ep',eq,map_add,E.seq.zero_pt,add_zero])
  rw [← ex,← ey,add_assoc,← map_add] at eq
  rw [ee,ee',E.seq.inj s (add_left_cancel eq),VectorCoords.val_add]

namespace Pack
variable (t : Pack P τ)

open Limits in
lemma stage [ExpTheory] (b : P.K) (hb : F τ b 0 ≠ 0) (k) :
    Nonempty (Stage τ b (t.dir k)) := by
  have U : IsAffineOpen (t.r.f ⁻¹ᵁ PSpace.chart b) := by
    rw [← prod.lift_snd t.r.A.alg.π t.r.f,Scheme.Hom.comp_preimage]
    have := t.r.closed
    exact (PSpace.isAffineOpen_relChart _ b).preimage _
  obtain ⟨I,_,⟨c⟩⟩ := t.E.vector
  choose z reg shift using fiber (s := qc) t.E c U
  let V := t.lift.symm.toLinearMap ∘ₗ t.E.i.d qc ∘ₗ (c.lie qc).symm.toLinearMap
  have liftV d : t.lift (V d) = t.E.i.d qc ((c.lie qc).symm d) :=
    t.lift.apply_symm_apply _
  have rangeV (v) : zone τ v = 0 ↔ ∃ d, V d = v := by
    rw [← map_eq_zero_iff t.L t.L.injective,← t.proj,t.E.seq.exact_d qc]
    constructor
    · rintro ⟨u,hu⟩
      refine ⟨c.lie qc u, t.lift.injective ?_⟩
      rw [liftV,LinearEquiv.symm_apply_apply,hu]
    · rintro ⟨d,rfl⟩
      exact ⟨_,(liftV d).symm⟩
  refine ⟨I,Fintype.ofFinite I,fun v i => t.eval (z i) v,?_,V,rangeV,?_,
    fun i => t.poles_eval (reg i),
    fun i => t.compatible_eval k _ (reg i _ (t.mem hb)), t.compF k hb⟩
  · intro v n
    simp only [eval,map_add,t.pt_int,add_zero]
  · intro v hv d
    funext i
    have hw : F τ b (v+V d) ≠ 0 := by
      rwa [F,map_add,(rangeV _).mpr ⟨d,rfl⟩,add_zero]
    have e : t.pt (v+V d) = t.pt v + t.E.i.pt qc
        (t.E.ker.exp qc ((c.lie qc).symm d)) := by
      rw [map_add,pt_exp,← liftV]; rfl
    simpa only [c.val_exp,LinearEquiv.apply_symm_apply] using!
      shift i _ _ (t.mem hv) (t.mem hw) _ e

end Pack

theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.Jets.ThetaJet.assemblyStep
    [RealizePoints] [RealizationTheory] [ExpTheory] [Analytic.SmoothChow] :
    ThetaJet where
  equip {g} D τ h {ι} _ y hy f hf := by
    obtain rfl := hf.value
    let T := Subtype.val ∘ f
    have u : Variation T := by
      refine ⟨(Analytic.regAt_subtype_val.comp hf.iso.holAt).analyticAt,
        fun z => (f z).property.1, fun a b hb => ?_⟩
      obtain ⟨p,hp,e⟩ := hy.relation a b hb
      refine ⟨p,hp,?_⟩
      filter_upwards [hf.iso.holAt.continuousAt.eventually e,hf.germ] with z hz e
      rw [show y (f z) = z from e] at hz
      exact hz
    obtain ⟨P,_,hP⟩ := Power.exists_good (u.siegel 0) ∅
    obtain ⟨r⟩ := RealizePoints.arithmetic (hP.self_of_nhds (u.siegel 0)) h
    obtain ⟨t⟩ := Pack.create r
    exact ⟨_,t.f, by rw [t.hmark]; exact t.r.eq,_,t.model,
      u.transfer t.r.good t.transverse_ok t.stage⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Pulse
