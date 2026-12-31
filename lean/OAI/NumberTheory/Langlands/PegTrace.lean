module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Florid
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Snap
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Divisor
public import OAI.NumberTheory.Langlands.Schatten.TC
public import OAI.NumberTheory.Langlands.FiniteOffOne
import OAI.NumberTheory.Langlands.Harmonic.TraceProof
import OAI.NumberTheory.Langlands.Schatten.Dual

/-!
# Reference traces (att:trace)

Deduced from the conclusion of attainment (which is proved separately,
by eliminating a unary correction). We also recover the full reference-pair
alignment (arbitrary reference pose missing profile support, not necessarily
missing permissions).
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open HeckeLFunctions Permission TimeGroup _root_.MeasureTheory CompactlySupported

variable (G : Ground) {b : C_c(G.Z, ℝ)} {f : G.Z}

abbrev pinOpen (f : G.Z) : IsOpen ({f}ᶜ : Set G.Z) :=
  isClosed_singleton.isOpen_compl

lemma not_pinOpen (f : G.Z) : f ∉ ({f}ᶜ : Set G.Z) := by simp

abbrev pinned (hb : f ∉ tsupport b) : CcOn ({f}ᶜ : Set G.Z) :=
  ⟨b, Set.subset_compl_singleton_iff.mpr hb⟩

/-- Unary profile at relative pose `f`. -/
def pegProfile (hb : f ∉ tsupport b) : C_c(G.Pt, ℝ) :=
  (G.divPull (peg (G.pinOpen f) (G.not_pinOpen f))
    ((pair _ (G.pinOpen f)).graph G.Pt PairIdx.two (G.pinned hb))).1 (0 : Fin 1)

lemma pegProfile_spec [G.DivPull] (hb : f ∉ tsupport b) :
    G.divPull (peg (G.pinOpen f) (G.not_pinOpen f))
      ((pair _ (G.pinOpen f)).graph G.Pt PairIdx.two (G.pinned hb)) =
        (single G.Z).unary G.Pt (0 : Fin 1) (G.pegProfile hb) ∧
      ∀ χ, G.pegProfile hb χ = scale f * ∫ z, b (f * z) ∂G.contact χ := by
  obtain ⟨p, hp, eq⟩ :=
    (G.divPull_spec (peg (G.pinOpen f) (G.not_pinOpen f))).graph_eq
      PairIdx.two (G.pinned hb) rfl
  have : G.pegProfile hb = p := by
    unfold pegProfile
    rw [hp, unary_fst]
    exact Pi.single_eq_same ..
  rw [this]
  refine ⟨hp, fun χ => ?_⟩
  specialize eq χ
  change p χ = scale f * ∫ z, b (f * z / 1) ∂G.contact χ at eq
  simpa only [div_one] using eq

lemma integrable_pegProfile (hb : f ∉ tsupport b)
    (χ : G.Pt) (h : FiniteOffOne (G.contact χ)) :
    Integrable (fun z => b (f * z)) (G.contact χ) := by
  let e := Homeomorph.mulLeft f
  have hs : tsupport (fun z => b (f * z)) = e ⁻¹' tsupport b :=
    tsupport_comp_eq_preimage b e
  apply h.integrable (f := fun z => b (f * z)) (b.continuous.comp e.continuous)
  · rw [HasCompactSupport, hs]
    exact e.isCompact_preimage.mpr b.hasCompactSupport
  · rw [hs]
    change f * 1 ∉ tsupport b
    simpa only [mul_one] using hb

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground

namespace OAI.NumberTheory.Langlands.Harmonic

open FundamentalCurve.Context HeckeLFunctions TimeGroup Schatten PTensor InnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
attribute [local instance low] InnerProductSpace.complexToReal

/-- Unary substitution at relative pose f, on the cross summand. -/
def pegFold (f : TimeGroup K) :
    H ⊗π[ℝ] H →L[ℝ] Tens 1 H :=
  H.pullTens (toFree fun i : Fin 2 => ⟨(0 : Fin 1), if i = 0 then f else 1⟩) ∘L
    Tens.pair 0 1

lemma pegFold_tmul (f : TimeGroup K) (x y : H) :
    H.pegFold f (x ⊗πₜ[ℝ] y) = PSquare.mul ℝ
      (Legs.single ℂ (0 : Fin 1) (H.pull f x)) (Legs.single ℂ (0 : Fin 1) y) := by
  unfold pegFold
  rw [ContinuousLinearMap.comp_apply, Tens.pair_tmul, pullTens_mul]
  change PSquare.mul ℝ (H.pullLegs _ (Legs.single ℂ _ _))
    (H.pullLegs _ (Legs.single ℂ _ _)) = _
  rw [pullLegs_single, pullLegs_single]
  change PSquare.mul ℝ _ (Legs.single ℂ _ (H.pull 1 y)) = _
  rw [pull_one]; rfl

abbrev pegAdjoint (f : TimeGroup K) : H →L[ℝ] H :=
  ((H.pull f).restrictScalars ℝ).adjoint

lemma pegFold_trace (f : TimeGroup K) (t : H ⊗π[ℝ] H) :
    PSquare.trace (H.pegFold f t) = Schatten.trace (crossOp t ∘L H.pegAdjoint f) := by
  obtain ⟨e, he⟩ := crossOp_tc (E := H) (F := H)
  have eq : PSquare.trace ∘L H.pegFold f =
      TC.pairing (H.pegAdjoint f) ∘L
        e.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext x y
    change PSquare.trace (H.pegFold f (x ⊗πₜ[ℝ] y)) =
      TC.pairing _ (e (x ⊗πₜ[ℝ] y))
    rw [pegFold_tmul, PSquare.trace_mul, TC.pairing_apply, he,
      crossOp_tmul, comp_rankOne, Schatten.trace_rankOne]
    unfold pegAdjoint
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (Legs.isingle ℝ (0 : Fin 1)).inner_map_map (H.pull f x) y
  rw [← he, (e t).isTraceClass.trace_comp_comm, ← TC.pairing_apply]
  exact DFunLike.congr_fun eq t

end OAI.NumberTheory.Langlands.Harmonic

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open HeckeLFunctions TimeGroup Schatten CompactlySupported Forms Permission
open CategoryTheory
open scoped PTensor

variable {k : Type} [Field k] [Points k] {K : Kit k}
  [ContinuousConstSMul K.G.Z K.G.Pt] [K.G.DivPull]
  {m : Metering K} {d : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ}
  (fl : m.Florid d)
  (lights : ∀ P t p, m.Lights P t p ↔ wtT K.H.quat t = wtP K.H d P p)
  {U : Set K.G.Z} (hU : IsOpen U)
  {f : K.G.Z}
  {t : K.H ⊗π[ℝ] K.H}

attribute [local instance low] InnerProductSpace.complexToReal

local notation "P" => pair U hU
local notation "i" => (0 : Fin 2)
local notation "j" => (1 : Fin 2)

include lights

omit [ContinuousConstSMul K.G.Z K.G.Pt] [K.G.DivPull] in
private lemma peg_lights (b : CcOn U)
    (ht : crossProj K.H.quat t = -((2 : ℝ)⁻¹ • graphOpR K.H b))
    {p} (hp : d p = 1) :
    m.Lights P (Tens.pair i j t)
      ((P).graph K.G.Pt PairIdx.two b -
        (P).unary _ i (graphMu b.val • p) - (P).unary _ j (graphNu b.val • p)) := by
  rw [lights, map_sub (wtP K.H d P), map_sub (wtP K.H d P), wtP_graph,
    wtP_unary, wtP_unary, wtGraph_apply]
  simp only [map_smul, hp, smul_eq_mul, mul_one, ← ht]
  apply (wtT_pair K.H.quat PairIdx.two t).trans
  exact (show ∀ a b c : Weight 2 K.H, c = a + b + c - a - b from fun _ _ _ => by abel) _ _ _

include fl

/-- `att:trace`, first identity. -/
theorem peg_trace {b : C_c(K.G.Z, ℝ)} (hb : f ∉ tsupport b)
    (ht : crossProj K.H.quat t = -((2 : ℝ)⁻¹ • graphOpR K.H b)) :
    d (K.G.pegProfile hb) = scale f * graphMu b + graphNu b + PSquare.trace (K.H.pegFold f t) := by
  obtain ⟨p, hp, -⟩ := fl.unit
  have a := peg_lights lights (K.G.pinOpen f) (K.G.pinned hb) ht hp
  have e := (fl.single _ _).mp
    (fl.pull (peg (K.G.pinOpen f) (K.G.not_pinOpen f)) a)
  let f' := peg (K.G.pinOpen f) (K.G.not_pinOpen f)
  rw [map_sub (K.G.divPull f'), map_sub (K.G.divPull f'), (K.G.pegProfile_spec hb).1,
    K.G.divPull_unary, K.G.divPull_unary, peg_0, peg_1] at e
  simp only [Prod.fst_sub, unary_fst, Pi.sub_apply, Pi.single_eq_same, map_sub, fl.turn] at e
  change PSquare.trace (K.H.pegFold f t) = d (K.G.pegProfile hb) -
    scale f * d (graphMu b • p) - scale (1 : K.G.Z) * d (graphNu b • p) at e
  rw [e]
  simp only [map_smul, hp, smul_eq_mul, mul_one, scale_one, one_mul]
  abel

/-- `att:trace`, operator version. -/
theorem peg_trace_op {b : C_c(K.G.Z, ℝ)} (hb : f ∉ tsupport b)
    (h : IsTraceClass (graphOpR K.H b)) :
    IsTraceClass (graphOpR K.H b ∘L K.H.pegAdjoint f) ∧
      d (K.G.pegProfile hb) =
        scale f * graphMu b + graphNu b -
          2⁻¹ * Schatten.trace (graphOpR K.H b ∘L K.H.pegAdjoint f) := by
  obtain ⟨e, he⟩ := Harmonic.crossOp_tc (E := K.H) (F := K.H)
  obtain ⟨s, hs⟩ := e.surjective h.toTC
  have hs' : crossOp s = graphOpR K.H b := by rw [← he, hs]; rfl
  have hproj : crossProj K.H.quat (-((2 : ℝ)⁻¹ • s)) = -((2 : ℝ)⁻¹ • graphOpR K.H b) := by
    rw [map_neg, map_smul, crossProj_apply, hs',
      K.H.quat.proj_eq (commutes_graphOpR K.H b)]
  refine ⟨h.comp _, ?_⟩
  rw [peg_trace fl lights hb hproj, map_neg, map_smul, map_neg, map_smul,
    Harmonic.pegFold_trace, hs', smul_eq_mul, sub_eq_add_neg]

open Context

/-- Second projection. -/
abbrev pegSecond (K : Kit k) {U : Set K.G.Z} (hU : IsOpen U) :
    pair U hU ⟶ single K.G.Z :=
  ofLabel (coord _ j)

/-- `att:reference`, unrestricted form, now a corollary. -/
theorem peg_reference (b : CcOn U) (hb : f ∉ tsupport b.val)
    (ht : crossProj K.H.quat t = -((2 : ℝ)⁻¹ • graphOpR K.H b))
    {p} (hp : d p = 1) :
    m.Lights P
      (Tens.pair i j t - K.H.pullTens (pegSecond K hU).sub (K.H.pegFold f t))
      ((P).graph K.G.Pt PairIdx.two b -
        (P).unary _ i (graphMu b.val • p) -
        (P).unary _ j (K.G.pegProfile hb - (graphMu b.val * scale f) • p)) := by
  let u := K.G.pegProfile hb - (graphMu b.val * scale f) • p
  let v := graphNu b.val • p
  have a : m.Lights (single K.G.Z) (K.H.pegFold f t)
      ((single K.G.Z).unary K.G.Pt (0 : Fin 1) (u - v)) := by
    rw [fl.single, unary_fst, Pi.single_eq_same]
    unfold u v
    rw [map_sub, map_sub, peg_trace fl lights hb ht,
      map_smul, map_smul, hp, mul_comm _ (scale f)]
    simp only [smul_eq_mul, mul_one]
    abel
  have a' := fl.pull (pegSecond K hU) a
  rw [K.G.divPull_unary] at a'
  change m.Lights _ _ ((P).unary _ j (K.G.turn 1 (u - v))) at a'
  rw [K.G.turn_one, LinearMap.id_apply] at a'
  rw [lights, map_sub (wtT K.H.quat),
    (lights ..).mp (peg_lights lights hU b ht hp), (lights ..).mp a',
    ← map_sub (wtP K.H d P), map_sub ((P).unary K.G.Pt j)]
  apply congrArg (wtP K.H d P)
  unfold u v
  abel

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
