module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Domains
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticCover
public import OAI.Analysis.AnalyticPlots
import OAI.NumberTheory.Transcendence.IteratedPeriods.LegendreMarkings
import OAI.Topology.UniversalCover
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Expresses

/-!
# Analytic continuation on the Legendre parameter line

We lift a marked patch to the universal cover and identify the matrix
of continuation around a loop with transport in the initial basis.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry

open Set Filter Matrix
open scoped _root_.Topology

@[expose] public section

def ambient := range encode

def asPoint : line.domain ≃ₜ ambient where
  toFun x := ⟨parameterCoordinates (x.val ()), ⟨x, encode_eq x⟩⟩
  invFun y := ⟨place (y.val 0), by
    obtain ⟨x,h⟩ := y.property
    rw [← h, encode_first]
    exact x.property⟩
  left_inv _ := rfl
  right_inv y := by
    refine Subtype.ext (show parameterCoordinates (y.val 0) = y.val from ?_)
    obtain ⟨x,h⟩ := y.property
    rw [← h, encode_first, encode_eq]
  continuous_toFun := Continuous.subtype_mk
    (encode_embedding.continuous.congr encode_eq) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine continuous_pi fun _ => ?_
    exact (continuous_apply (0 : Fin 2)).comp (continuous_subtype_val (p := (· ∈ ambient)))

lemma asPoint_val (x : line.domain) : (asPoint x).val = encode x := (encode_eq x).symm

lemma base_mem_ambient {z : ℂ} (h : IsSmoothParameter z) : parameterCoordinates z ∈ ambient :=
  (asPoint ⟨_,(good _).mpr h⟩).property

lemma mem_ambient (y : Fin 2 → ℂ) :
    y ∈ ambient ↔ y 0 * (y 0 - 1) * y 1 = 1 := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [encode_eq]
    exact mul_inv_cancel₀ ((good (x.val ())).mp x.property).ne
  intro h
  refine (show parameterCoordinates (y 0) = y from ?_) ▸ base_mem_ambient ?_
  · funext i
    fin_cases i
    · rfl
    · exact inv_eq_of_mul_eq_one_right h
  · constructor <;> intro he <;> simp [he] at h

open MvPolynomial in
lemma ambient_locus (x : ambient) : algLocus qbar x.val ⊆ ambient := by
  let p : MvPolynomial (Fin 2) qbar := X 0 * (X 0 - 1) * X 1 - 1
  have e (y) : y ∈ ambient ↔ aeval y p = 0 := by simp [mem_ambient, p, sub_eq_zero]
  exact fun _ hy => (e _).mpr (hy p ((e _).mp x.property))

/-- Projection from the affine coordinates. -/
abbrev decode : C(ambient, line.domain) := ⟨asPoint.symm, asPoint.symm.continuous⟩

end

variable {T : Type} [TopologicalSpace T] {q : C(T,line.domain)}

public lemma agree [LocallyPathConnectedSpace T] (s : F.Sheet (Fin 2) q) (x : T)
    {U} (p : Patch U) (hx : (q x).val ∈ U) (e : p.b ⟨_,hx⟩ = s.b x) :
    ∀ᶠ y in 𝓝 x, ∃ h : (q y).val ∈ U, p.b ⟨_,h⟩ = s.b y := by
  have m : {y | (q y).val ∈ U} ∈ 𝓝 x :=
    (continuous_subtype_val.comp q.continuous).continuousAt (p.isOpen.mem_nhds hx)
  filter_upwards [m, pathComponentIn_mem_nhds m] with y hy h
  obtain ⟨u,hu⟩ := h
  let v : Path (⟨_,hx⟩ : U) ⟨_,hy⟩ :=
    { toFun := fun t => ⟨_,hu t⟩
      continuous_toFun :=
        (continuous_subtype_val.comp (q.continuous.comp u.continuous)).subtype_mk _
      source' := Subtype.ext (congrArg (fun z => (q z).val) u.source)
      target' := Subtype.ext (congrArg (fun z => (q z).val) u.target) }
  refine ⟨hy,?_⟩
  rw [← p.travels (.mk v), e]
  exact s.travels (.mk u)

open scoped Matrix.Norms.Elementwise

lemma hol [LocallyPathConnectedSpace T]
    (cal : CalibrationDictionary) (e : Frame) (s : F.Sheet (Fin 2) q) :
    OAI.Analysis.AnalyticAlongPlots (fun t => (asPoint (q t)).val) (fun t => (F.comparison e (s.b t)).val) := by
  intro n _ v φ h
  obtain ⟨U,hx,p,-,he⟩ := F.exists_patch (q (φ v)) (s.b (φ v))
  have ac : AnalyticAt ℂ (fun t => (q (φ t)).val) v :=
    let f : (Fin 2 → ℂ) →L[ℂ] Unit → ℂ :=
      ContinuousLinearMap.pi fun _ => .proj 0
    (f.analyticAt _).comp h.analyticAt
  refine (((cal.varies.frame e).analytic p _ hx).comp (f := fun t => (q (φ t)).val) ac).congr ?_
  filter_upwards [h.eventually_continuousAt.self_of_nhds.eventually (agree s (φ v) p hx he)] with t ht
  obtain ⟨ht,het⟩ := ht
  rw [← het, ← p.comparisonFamily_comparison]
  rfl

lemma seed {U} (p : Patch U) (x : U) :
    ∃ (T : Type) (_ : TopologicalSpace T) (q : C(T,line.domain)),
      IsCoveringMap q ∧ ∃ (s : F.Sheet (Fin 2) q) (o : T) (hx : (q o).val ∈ U),
        x = ⟨_,hx⟩ ∧ p.b ⟨_,hx⟩ = s.b o := by
  have := Analytic.CManifold.slc (Unit → ℂ)
  have := line.isOpen_domain.stronglyLocallyContractibleSpace
  obtain ⟨P⟩ := OAI.Topology.exists_universalCover (p.inc x)
  have hx : (P.proj P.origin).val ∈ U := P.proj_origin.symm ▸ x.property
  obtain ⟨s,hs⟩ := F.exists_sheet P.proj P.origin (p.b ⟨_,hx⟩)
  exact ⟨_,_,P.proj,P.covering,s,P.origin,hx,
    Subtype.ext (congrArg Subtype.val P.proj_origin).symm,hs.symm⟩

lemma slide (e : Frame) {x y} (b : F.Mark (Fin 2) x)
    (p : Path x y) (g : Path x x) (eq : ∀ t, p t = g t) :
    F.comparison e (F.transportFrame (.mk p) b) = F.comparison e (F.transportFrame (.mk g) b) := by
  obtain rfl : x = y := by simpa using (eq 1).symm
  rw [show p = g from Path.ext (funext eq)]

lemma transport (cal : CalibrationDictionary) (e : Frame) {x}
    (b : F.Mark (Fin 2) x) (p : Path.Homotopic.Quotient x x) (v) :
    F.vec b (((F.comparison e b)⁻¹ * F.comparison e (F.transportFrame p b)).val *ᵥ v) = F.transport ℂ p (F.vec b v) := by
  have exp (a : F.Mark (Fin 2) x) :
      Expresses (F.comparison e a).val (fun i => F.castB x (a i)) (fun j => F.period x (e j)) :=
    ⟨((cal.cal.well _).displays e a _).mpr rfl⟩
  rw [← F.vec_transportFrame, F.vec_def, F.vec_def, (exp b).mulVec, (exp (F.transportFrame p b)).mulVec, mulVec_mulVec,
    ← Units.val_mul, mul_inv_cancel_left]

/-- On the full parameter domain: a marking with loop action precisely
transport in the given marked basis. Choose any represented patch. -/
public theorem CalibrationDictionary.network (cal : CalibrationDictionary)
    {e : Frame} {U} {p : Patch U} {B : ComparisonBranch} (h : Represents e B p) (x : U) :
    ∃ M : AnalyticCover (asPoint (p.inc x)) (B.chart.comparison : _ → Matrix (Fin 2) (Fin 2) ℂ),
      ∀ (g : Path.Homotopic.Quotient _ _) v,
        F.vec (p.b x) ((M.loopMatrix g).val *ᵥ v) = F.transport ℂ (g.map decode) (F.vec (p.b x) v) := by
  obtain ⟨T,_,q,hq,s,o,hx,rfl,he⟩ := seed p x
  have := line.isOpen_domain.locallyPathConnectedSpace
  have := Curves.Covering.locallyPath hq
  let M : AnalyticCover (asPoint (q o)) (B.chart.comparison : _ → Matrix (Fin 2) (Fin 2) ℂ) := {
    Sheet := T
    projection := asPoint ∘ q
    isCoveringMap := hq.homeomorph_comp asPoint
    basepoint := o
    projection_basepoint := rfl
    matrix t := F.comparison e (s.b t)
    analytic := hol cal e s
    eventually_matrix_eq := by
      filter_upwards [agree s o p hx he] with t ht
      obtain ⟨ht,het⟩ := ht
      rw [Function.comp_apply, asPoint_val, ← het]
      exact (h.2 ⟨_,ht⟩).symm }
  refine ⟨M, fun g v => ?_⟩
  have endpt :
      M.matrix (M.loopEndpoint g) = F.comparison e (F.transportFrame (g.map decode) (s.b o)) := by
    induction g using Path.Homotopic.Quotient.ind with
    | mk g =>
      obtain ⟨δ,hδ⟩ := M.exists_pathLift_basepoint g
      change F.comparison e (s.b (M.loopEndpoint _)) = _
      rw [← s.travels (.mk δ)]
      exact slide e (s.b o) (δ.map q.continuous) (g.map decode.continuous)
        (fun t => congrArg decode (hδ t))
  rw [AnalyticCover.loopMatrix, endpt, he]
  exact transport cal e _ _ v

end OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry
