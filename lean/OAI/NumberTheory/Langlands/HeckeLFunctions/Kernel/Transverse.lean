module

public import OAI.NumberTheory.Langlands.KernelGate
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Pieces

/-!
# Scalar transverse diagonal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {P Q : Permission (TimeGroup K)}
open _root_.CategoryTheory
open Permission

/-- Inputs from cohomological model. -/
structure Geometry (H : Harmonic K) : Prop where
  mixed : H.MixedTrace
  natural {P Q : Permission (TimeGroup K)} (s : P ⟶ Q) :
    H.KernelPull (deg K) s (pullD s)

abbrev curveD (u : C_c(PlacePt K, ℂ)) :=
  (single (TimeGroup K)).unaryC _ (0 : Fin 1) u

abbrev squareD {U : Set (TimeGroup K)} (hu : IsOpen U) (b : CcOnC U) :=
  (pair U hu).graphC (PlacePt K) PairIdx.two b

variable {U : Set (TimeGroup K)} (hu : IsOpen U) (hna : 1 ∉ U)

def diagSub (hna : 1 ∉ U) : single (TimeGroup K) ⟶ pair U hu :=
  ⟨dd, (respect_iff _).2 (by
    intro p z hz
    rw [allowed_eq (by rfl)]
    change 1 ≠ z * 1
    rw [mul_one]
    intro e; subst z; exact hna hz
    )⟩

variable [(land K).DivPull]

lemma pullD_diag (b : CcOnC U) :
    ∃ u : C_c(PlacePt K, ℂ), pullD (diagSub hu hna) (squareD hu b) = curveD u ∧
      ∀ x, u x = ∫ z, b.val z ∂x.contact := by
  obtain ⟨u,h,e⟩ := pullD_graph_eq (diagSub hu hna) PairIdx.two b rfl
  refine ⟨u,h,fun x => ?_⟩
  rw [e]; change ∫ z, swing 1 1 b.val z ∂x.contact = _
  rw [swing_one]

variable {H : Harmonic K} [Nontrivial H]

omit [(land K).DivPull] in
/-- Supertrace and class identity whenever diagonal transverse. -/
theorem transverse_st (g : Geometry H) (b : CcOnC U) (w : H.R 2) (hw : H.KernelGraph b w)
    (u : C_c(PlacePt K, ℂ)) (h : pullD (diagSub hu hna) (squareD hu b) = curveD u) :
    H.graphSTr b = deg K u ∧ H.pullR dd w = deg K u • H.e (0 : Fin 1) := by
  have kh := g.natural (diagSub hu hna)
    ((H.kernel_graph_iff (deg K) hu b w).2 hw)
  change H.Kernel (deg K) (pullD (diagSub hu hna) (squareD hu b)) (H.pullR dd w) at kh
  rw [h] at kh
  have ku := H.kernel_unary (P := single (TimeGroup K)) (deg K) (0 : Fin 1) u
  have e : H.pullR dd w = deg K u • H.e (0 : Fin 1) := kh.unique g.mixed ku
  refine ⟨?_,e⟩
  rw [← hw.diagonal, e]
  change H.q.top (deg K u • H.ornt) = _
  rw [map_smul, H.top_ornt, smul_eq_mul, mul_one]

abbrev miss (b : C_c(TimeGroup K, ℂ)) (hb : 1 ∉ tsupport b) :
    CcOnC ({1}ᶜ : Set (TimeGroup K)) :=
  ⟨b, fun z hz he => hb ((show z = 1 from he) ▸ hz)⟩

/-- Scalar transverse formula, general continuous compact profiles with TC graph operator. -/
theorem transverse (g : Geometry H) (b : C_c(TimeGroup K, ℂ))
    (hb : 1 ∉ tsupport b) (ht : Schatten.IsTraceClass (graphOp H b)) :
    let hu : IsOpen ({1}ᶜ : Set (TimeGroup K)) := isClosed_singleton.isOpen_compl
    ∃ u : C_c(PlacePt K, ℂ),
      pullD (diagSub hu (by simp)) (squareD hu (miss b hb)) = curveD u ∧
      (∀ x, Integrable b x.contact ∧ u x = ∫ z, b z ∂x.contact) ∧
      H.graphSTr b = deg K u ∧
      HasSum (fun v => ∫ x, u x ∂placeProb K v) (deg K u) ∧
      (Function.support (piece (.id ℚ) u)).Finite := by
  intro hu
  have hn : (1 : TimeGroup K) ∉ ({1}ᶜ : Set (TimeGroup K)) := by simp
  obtain ⟨u,h,e⟩ := pullD_diag hu hn (miss b hb)
  obtain ⟨w,hw⟩ := (H.exists_kernelGraph_iff g.mixed _).2 ht
  refine ⟨u, h, fun x => ⟨?_,e x⟩,
    (transverse_st hu hn g (miss b hb) w hw u h).1, ?_, piece_finite ..⟩
  · exact x.good_contact.finite.integrable b.continuous b.hasCompactSupport hb
  · simpa only [piece_deg_rational] using piece_deg_hasSum (.id ℚ) u

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
