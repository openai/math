module

public import OAI.Yamabe.TorusCap.Boundary.CuttingSeam
public import OAI.Yamabe.TorusCap.Boundary.CuttingCertificate
public import OAI.Yamabe.TorusCap.Boundary.OrientedMatching
import OAI.Yamabe.TorusCap.OrientedCapEmbedding

/-!
The splitting certificate respects complex orientations when the restriction maps
intertwine the chosen complex structures.
-/

namespace OAI

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Cutting.CutCertificate
open Manifolds Gauge

variable {p : BoundaryAction} {jpG : ComplexStructure (Lie p.GaugeGroup)} {jpTr : ComplexStructure p.TraceSpace}
  {w : BoundarySubgroup p}

/-- Inclusion on row targets respects complex structures,
by the row inclusion formula differentiated at zero. -/
private theorem row_comparison_commutes {B : BoundaryTarget w} {S : BoundaryTarget w.diag}
    {b : p.TraceSpace → B.Target} {s : (p.prod p).TraceSpace → S.Target} {jb : ComplexStructure B.Target} {js : ComplexStructure S.Target}
    (vb : B.Valid b) (vs : S.Valid s)
    (linb : B.ComplexLinearRow b jpTr jb) (lins : S.ComplexLinearRow s (jpTr.prod jpTr) js)
    (surj : Function.Surjective (fderiv ℝ b 0))
    (ι : B.Target →L[ℝ] S.Target) (diag : ∀ v, ι (b v) = s (v, v)) (z : B.Target) :
    ι (jb z) = js (ι z) := by
  let d := (ContinuousLinearMap.id ℝ p.TraceSpace).prod (ContinuousLinearMap.id ℝ p.TraceSpace)
  have h := ι.hasFDerivAt.comp 0 (vb.contDiff.differentiable (by simp) _).hasFDerivAt
  rw [show ι ∘ b = s ∘ d from funext diag] at h
  have e := h.unique
    ((vs.contDiff.differentiable (by simp) _).hasFDerivAt.comp 0 d.hasFDerivAt)
  have eq (v) : ι (fderiv ℝ b 0 v) = fderiv ℝ s (0, 0) (v, v) := DFunLike.congr_fun e v
  obtain ⟨v, rfl⟩ := surj z
  rw [← linb, eq, eq]
  exact lins (0, 0) (v, v)

variable {m n : ℕ} {T : Fin m → Type} {N : Fin n → Type}
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
  [∀ i, NormedAddCommGroup (N i)] [∀ i, NormedSpace ℝ (N i)]

variable {c l r : InteriorProblem p}
  {cfg : c.Configurations →ᴬ[ℝ] (l.prod r).Configurations} {tgt : c.EquationSpace →L[ℝ] (l.prod r).EquationSpace}
  {gau : c.GaugeGroup →G (l.prod r).GaugeGroup}
  {normal : (l.prod r).Configurations →ᴬ[ℝ] ∀ i, N i} {q : (l.prod r).Configurations →ᴬ[ℝ] p.TraceSpace}
  {t : ∀ i, (l.prod r).Configurations →ᴬ[ℝ] T i} {d : ∀ i, (l.prod r).EquationSpace →L[ℝ] T i}
  (h : CutCertificate c (l.prod r) cfg tgt gau normal q t d)

private theorem gaugeSplitting_derivative (ξ : Lie (c.Group w)) :
    ((h.rho w).dLie ξ).1 = (gau.dLie ξ.1.1, ξ.1.2) := by
  rw [rho, LiePullback.dLie_lift, SmoothGroupHom.dLie_comp, ContinuousLinearMap.comp_apply,
    InteriorProblem.dLie_gi, InteriorProblem.dLie_gw]

/-- Extend on the left at the level of restricted gauges:
the extra Lie algebra trace condition is preserved. -/
private theorem exists_exterior_lift (lift : Function.Surjective (fun η => (gau.dLie η).1))
    (ξ : Lie ((l.prod r).Group w.diag)) :
    ∃ η, ((h.rho w).dLie η).1.1.1 = ξ.1.1.1 := by
  obtain ⟨η, hη⟩ := lift ξ.1.1.1
  have e : c.gaugeTrace.dLie η = w.traceHom.dLie ξ.1.2 := by
    have h₁ : (l.gaugeTrace.prodMap r.gaugeTrace).dLie (gau.dLie η) = (c.gaugeTrace.dLie η, c.gaugeTrace.dLie η) :=
      h.trace_velocity η
    have h₂ : (l.gaugeTrace.prodMap r.gaugeTrace).dLie ξ.1.1 = (w.traceHom.prod w.traceHom).dLie ξ.1.2 := ξ.2
    rw [SmoothGroupHom.dLie_prod] at h₂
    rw [SmoothGroupHom.dLie_prodMap] at h₁ h₂
    exact (congrArg Prod.fst h₁.symm).trans
      ((congrArg l.gaugeTrace.dLie hη).trans (congrArg Prod.fst h₂))
  refine ⟨⟨(η, ξ.1.2), e⟩, ?_⟩
  rw [h.gaugeSplitting_derivative]
  exact hη

include h in
theorem orientedMatching [∀ i, CompleteSpace (N i)]
    (jc : c.ComplexData jpG jpTr) (jl : l.ComplexData jpG jpTr) (jr : r.ComplexData jpG jpTr)
    (gl : l.IsEquivariantProblem) (gr : r.IsEquivariantProblem)
    (jg : ∀ ξ, gau.dLie (jc.gaugeStructure ξ) = (jl.prod jr).gaugeStructure (gau.dLie ξ))
    (jx : ∀ v, cfg.contLinear (jc.fieldStructure v) = (jl.prod jr).fieldStructure (cfg.contLinear v))
    (jy : ∀ y, tgt (jc.equationStructure y) = (jl.prod jr).equationStructure (tgt y))
    (lg : Function.Surjective (fun ξ => (gau.dLie ξ).1))
    (lx : Function.Surjective (fun x => (cfg x).1))
    (rx : Function.Surjective (fun x => (cfg x).2))
    (right : ∃ z, r.equation z = 0 ∧ jr.ComplexLinearAt z) :
    OrientedMatching c (l.prod r) cfg jc (jl.prod jr) := by
  obtain ⟨z, zero, hexact⟩ := right
  obtain ⟨x, rfl⟩ := rx z
  intro w B S b s _ rows vb vs gc gp fb fs K hs hb jw jb js linb lins surj
  obtain ⟨ι, diag, emb⟩ := h.make_emb rows vs gp
  obtain ⟨maps, lifts⟩ := h.orbits rows emb K hs
  refine signedCount_cap_embedding emb gc gl gr vb vs linb lins fb fs
    (h.compare rows vs gp fb fs).all_positive hb hs
    maps (fun x _ y _ => h.orbit_lift x y) lifts
    ?_ jx ?_ (h.exists_exterior_lift lg) ?_ x zero hexact
  · intro ξ
    apply Subtype.ext
    rw [h.gaugeSplitting_derivative, jc.gauge_apply, (jl.prod jr).gauge_apply, h.gaugeSplitting_derivative]
    exact Prod.ext (jg _) rfl
  · intro y
    exact Prod.ext (jy _) (row_comparison_commutes vb vs linb lins surj ι diag _)
  · intro v
    obtain ⟨u, hu⟩ := lx v
    obtain ⟨w, hw⟩ := lx 0
    refine ⟨u - w, ?_⟩
    dsimp only at hu hw ⊢
    rw [show cfg.contLinear (u - w) = cfg u - cfg w from cfg.contLinear_map_vsub u w]
    change (cfg u).1 - (cfg w).1 = v
    rw [hu, hw, sub_zero]

end Yamabe.TorusCap.Boundary.Cutting.CutCertificate

namespace Yamabe.TorusCap.Boundary.Cutting.JetTraces

open Manifolds Gauge

variable {p : BoundaryAction} {jpG : ComplexStructure (Lie p.GaugeGroup)} {jpTr : ComplexStructure p.TraceSpace}
  {c l r : InteriorProblem p}
  {cfg : c.Configurations →ᴬ[ℝ] (l.prod r).Configurations} {tgt : c.EquationSpace →L[ℝ] (l.prod r).EquationSpace}
  {gau : c.GaugeGroup →G (l.prod r).GaugeGroup}
  {a : JetTraces l} {b : JetTraces r} {f : Frame p}

/-- Apply to a spliced problem with gauge cut to an open subgroup.
The additional lifting conditions follow by supplying jets
on the other side. -/
theorem Splice.orientedMatching (s : Splice a b c cfg tgt gau)
    (ha : a.TraceConditions f) (hb : b.TraceConditions f)
    (U : OpenSubgroup c.GaugeGroup)
    (lift : ∀ u, c.gaugeTrace u ∈ connectedComponent 1 → u ∈ U)
    (jc : c.ComplexData jpG jpTr) (jl : l.ComplexData jpG jpTr) (jr : r.ComplexData jpG jpTr)
    (gl : l.IsEquivariantProblem) (gr : r.IsEquivariantProblem)
    (jg : ∀ ξ, gau.dLie (jc.gaugeStructure ξ) = (jl.prod jr).gaugeStructure (gau.dLie ξ))
    (jx : ∀ v, cfg.contLinear (jc.fieldStructure v) = (jl.prod jr).fieldStructure (cfg.contLinear v))
    (jy : ∀ y, tgt (jc.equationStructure y) = (jl.prod jr).equationStructure (tgt y))
    (right : ∃ z, r.equation z = 0 ∧ jr.ComplexLinearAt z) :
    OrientedMatching (c.cut U.inclG) (l.prod r) cfg (jc.cut U) (jl.prod jr) := by
  have hU : Function.Surjective U.inclG.dLie := by
    rw [U.dLie_inclG]
    exact Function.surjective_id
  have cut := s.cutCertificate ha hb U.inclG Subtype.val_injective hU
    (fun u hu => ⟨⟨u, lift u hu⟩, rfl⟩)
  refine cut.orientedMatching (jc.cut U) jl jr gl gr ?_ jx jy ?_ ?_ ?_ right
  · intro ξ
    rw [SmoothGroupHom.dLie_comp, U.dLie_inclG]
    exact jg ξ
  · intro ξ
    obtain ⟨η, he⟩ := hb.lie_jet_surjective (fun k => a.lieJets k ξ)
    obtain ⟨v, hv⟩ := (s.rangeL (ξ, η)).2 (fun k hk => (congrFun he ⟨k, hk⟩).symm)
    refine ⟨v, ?_⟩
    rw [SmoothGroupHom.dLie_comp, U.dLie_inclG]
    exact congrArg Prod.fst hv
  · intro x
    obtain ⟨y, he⟩ := hb.field_jet_surjective (fun k => a.configurationJets k x)
    obtain ⟨v, hv⟩ := (s.rangeX (x, y)).2 (fun k hk => (congrFun he ⟨k, hk⟩).symm)
    exact ⟨v, congrArg Prod.fst hv⟩
  · intro y
    obtain ⟨x, he⟩ := ha.field_jet_surjective (fun k => b.configurationJets k y)
    obtain ⟨v, hv⟩ := (s.rangeX (x, y)).2 (fun k hk => congrFun he ⟨k, hk⟩)
    exact ⟨v, congrArg Prod.snd hv⟩

end Yamabe.TorusCap.Boundary.Cutting.JetTraces

end

end

end OAI
