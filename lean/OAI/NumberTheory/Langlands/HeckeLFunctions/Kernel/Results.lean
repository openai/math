module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Package

/-!
# Statements for P3 kernel results in model coordinates

Explicit bundling of the main claims around the same harmonic representation, degrees,
graph and class formulas, etc., for clarity and assembly. These results are stated on the
model side of the geometric comparison.

* Scalar: any model square kernel w. We work independently of permissions at top filtration
  (via empty permissions). For any square graph profile, with permissions containing its
  support, `H.KernelGraph b w` says that the divisor class is top and represented by w.
* Field: similarly `Represents` in the twisted setup.
* Nuclear: combined criterion and substitutions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
open _root_.MeasureTheory TimeGroup CompactlySupported Schatten FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

section scalar
variable [LocalReg K] (H : Harmonic K)

structure ScalarResults : Prop where
  /- The geometric diagonal (restriction, action, composition). -/
  compatible : H.scalarChart.Compatible
  valid w : H.scalarChart.Valid w ↔ (H.R 2).gr.Homog 2 w
  geometric : H.scalarChart.Diagonal
  /- Graph criterion, action and supertrace. -/
  criterion b : (∃ w, H.KernelGraph b w) ↔ IsTraceClass (graphOp H b)
  action {b w} (h : H.KernelGraph b w) (d) :
    H.scalarChart.op w d = H.graphAverage b d
  trace {b w} (h : H.KernelGraph b w) :
    H.q.top (H.pullR dd w) = H.graphSTr b
  /- Regularized intersection. -/
  smooth (b : C_c(TimeGroup K, ℂ)) (hb : CylTest b) :
    ∃ w, H.KernelGraph b w ∧
      H.Kernel (deg K) (curveD (localDiag b hb)) (H.pullR dd w)

  /- Transverse intersection. -/
  transverse (b : C_c(TimeGroup K, ℂ))
      (hb : 1 ∉ tsupport b) (ht : IsTraceClass (graphOp H b)) :
    let hu : IsOpen ({1}ᶜ : Set (TimeGroup K)) := isClosed_singleton.isOpen_compl
    ∃ u : C_c(PlacePt K, ℂ),
      pullD (diagSub hu (by simp)) (squareD hu (miss b hb)) = curveD u ∧
      (∀ x, Integrable b x.contact ∧ u x = ∫ z, b z ∂x.contact) ∧
      H.graphSTr b = deg K u ∧
      HasSum (fun v => ∫ x, u x ∂placeProb K v) (deg K u) ∧
      (Function.support (piece (.id ℚ) u)).Finite
end scalar

section field
variable [LocalReg K] [FullLocal K] (H : Harmonic K)
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (E : HilbRep (ZF K ι)) [FiniteDimensional ℂ E]

structure FieldResults : Prop where
  /- The geometric diagonal (restriction, action, composition). -/
  compatible : (H.fieldChart E (KF K ι).index).Compatible
  valid w : (H.fieldChart E (KF K ι).index).Valid w ↔
    w ∈ H.invarPiece (roll (KF K ι)) (atEnds E (0:Fin 2) 1) 2
  geometric : (H.fieldChart E (KF K ι).index).Diagonal
  /- Coefficient graph action, supertrace and criterion. -/
  action {h : C_c(ℝ, ℂ)} (r : RangeD h) (w : H.RE (EndC E) 2) :
    Represents E (r.rolls (KF K ι)) (0 : Fin 2) 1 (r.graph E) w → GraphAction H E h w
  hit {h : C_c(ℝ, ℂ)} (r : RangeD h) :
    IsTraceClass ((H.flow 1 (KF K ι) E).integrate h) →
    ∃ w : H.RE (EndC E) 2, Represents E (r.rolls (KF K ι)) (0 : Fin 2) 1 (r.graph E) w

  /- Smooth coefficient graph; trace and places of regularized intersection. -/
  graph (h : TimeTest) :
    ∃ w, FieldTrace H E h w ∧
      HasSum (contribution E h) (H.supertrace (KF K ι) E h) ∧
      ∀ hu, H.supertrace (KF K ι) E h = (E.parameter hu).euler.trace h

  /- Coefficient transverse intersection. -/
  transverse (h : TimeTest) (r : RangeD h) (hna : 0 ∉ r.time) :
    TwistBy.map (.id ℂ _) (pullD (r.diagArrow K hna)) (r.graph E) = diagD E h
  local_transverse (h : TimeTest) (h0 : h 0 = 0)
      (x : Place F → PlacePt K) (hx : ∀ v, (x v).place ι = v) :
    HasSum (fun v => ∫ z,
      HilbRep.pulse h z.1.toAdd * E.flowRep.dual.char z ∂(x v).fieldContact ι)
      (H.supertrace (KF K ι) E h)
end field

section nuclear
open Nuc
open scoped NNReal ENNReal
variable [LocalReg K] [(land K).DivPull] [Wave K] (H : Harmonic K)

structure NuclearResults : Prop where
  /- Criterion, with nuclear diagonal and L¹ bound in `Conclusion`. -/
  conclusion : Conclusion H
  comparison : Compare (weightedGauge K) (fun f => weightedGauge K (normalize f))
  price : Compare (fun f => weightedGauge K (normalize f)) (Price.rt H)
  injective : Function.Injective (graphOp H)
  nuclear (b : C_c(TimeGroup K, ℂ)) :
    weightedGauge K b < ⊤ ↔ IsTraceClass (graphOp H b)
  norm (T : ℝ) :
    ∃ c d : ℝ≥0, ∀ b w, H.KernelGraph b w → Box T b →
      ‖w‖ₑ ≤ c * weightedGauge K b ∧ weightedGauge K b ≤ d * ‖w‖ₑ
  /- Regularized substitutions and their extension. `g` used in
     constructing nuclear rule; `c` in including smooth graph profiles. -/
  smooth : Works LinearMap.id (deg K) (smoothRule K) H

  extension : ∃ (g : Geometry H) (c : Calibration H),
    Works (toVertexL1 K) (degL1 K) (nuclearRule g conclusion.paid) H ∧
    ExtendsRule (toVertexL1 K) (includeSmooth c) (smoothRule K) (nuclearRule g conclusion.paid)
end nuclear

variable [Wave K] [FullLocal K]

structure Results (H : Harmonic K) : Prop where
  [regular : LocalReg K]
  [div : (land K).DivPull]
  nontrivial : Nontrivial H
  geometry : Geometry H
  expansion : PlaceLaw K
  scalar : ScalarResults H
  field {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (E : HilbRep (ZF K ι)) [FiniteDimensional ℂ E] :
    FieldResults H E
  nuclear : NuclearResults H

theorem Package.results {H : Harmonic K} (p : Package H) : Results H := by
  rcases p with @⟨hnt,dp,g,d,c,n,e⟩
  refine ⟨hnt,g,e,?_,?_,?_⟩
  · exact ⟨H.scalar_compatible, H.scalar_valid, H.scalar_diagonal,
      H.exists_kernelGraph_iff g.mixed, fun h => h.operator, fun h => h.diagonal,
      fun b hb => by
        obtain ⟨w,hw⟩ := reg_exists g.mixed c hb
        exact ⟨w,hw,reg_diagonal c hb hw ▸ H.kernel_unary (deg K) _ _⟩,
      transverse g⟩
  · intro F _ _ ι E _
    have hn : ((KF K ι).index : ℂ) ≠ 0 := by exact_mod_cast Subgroup.index_ne_zero_of_finite
    refine ⟨H.field_compatible E _ hn, H.field_valid E _, H.field_diagonal E _ hn,
      action H E, hit H E g, ?_,fun _ r => RangeD.transverse E r,?_⟩
    · intro h
      obtain ⟨w,hw⟩ := field_trace H E h g c
      exact ⟨w, hw, hw.places, fun hu => hw.expansion hu⟩
    · intro h h0 x hx
      obtain ⟨w,hw⟩ := field_trace H E h g c
      exact hw.stabilizer_trace h0 x hx
  · exact ⟨n, n.price.twist, n.price.compare_normal, n.price.injective, n.price.nuclear,
      n.price.norm g.mixed, smooth_works g c,
      g, c, nuclear_works g n.paid, nuclear_extends c g n.paid⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
