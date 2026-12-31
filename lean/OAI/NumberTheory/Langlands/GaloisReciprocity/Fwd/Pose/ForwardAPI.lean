module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Pulse
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.HasOutput.Output
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.MotionPoint
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.PMeter.Read

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open ArithmeticIntersections
open scoped Ac

variable {B : Base} (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [B.R.NeutralTensor]

/-- A motion which fixes the evaluation tangentially (on tower horizontals). -/
def Tangent (p : Nat.Primes) (e : (B.prime p).Eval) (z : T.Z) : Prop :=
  ∀ X : B.R.N, ∀ a : B.R.wires.pred X, T.D.sub.mem a →
    Tendsto (fun r =>
      let sp := B.P.sp p 0 r (B.R.ofN X)
      e.dx (sp a) (sp (T.D.eval z a)) / r) (𝓝[>] 0) (𝓝 0)

/-- Bridge to compact places. -/
structure Stabilized [Stabilizers T.K] : Prop where
  of_point (v : FinPlace ℚ) (x : PlacePt T.K) :
    x.rational = .finite v → ∃ e, ∀ z ∈ x.D, Tangent T v.p e z
  of_eval (v : FinPlace ℚ) (e : (B.prime v.p).Eval) :
    ∃ x : PlacePt T.K, x.rational = .finite v ∧ ∀ z ∈ x.D, Tangent T v.p e z

variable {M V : Type} [MeasurableSpace M] [MetricSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompactSpace M] [BorelSpace M] [FiniteDimensional ℂ V]
  {L : ℝ}

/-- Existence of an action preserving the marker space and realizing any kernel
constraints at tangential motions. -/
def Pulse.HasAction (c : Pulse B.P M V L) : Prop :=
  ∃ (γ : T.Z →* (V ≃ₗᵢ[ℂ] V)) (o : M),
    (∀ a, Continuous (fun z => γ z a)) ∧
    (∀ z x, γ z (c.u x) ∈ range c.u) ∧
    ∀ (p), p ∈ c.U → ∀ e z, Tangent T p e z → ∀ j : ℤ, z.1.toAdd = j * logPrime p →
      ∀ S : Set ℂ, IsClosed S → c.Bound p e j S →
        ⟪c.u o, γ z (c.u o)⟫_ℂ ∈ S

/-- Pose recovery statement. -/
def Result : Prop :=
  ∀ {B : Base} [B.Valid] [B.R.NeutralTensor] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    {M V : Type} [MeasurableSpace M] [MetricSpace M] [CompactSpace M] [BorelSpace M]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {L : ℝ} (c : Pulse B.P M V L), c.Valid → c.HasAction T

/-- Special case for forward phase, recovering the signal as a matrix coefficient. -/
def Weight : Prop :=
  ∀ {B : Base} [B.Valid] [B.R.NeutralTensor] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] (s : Signal),
    s.Valid → s.good ∈ cofinite → HasOutput B.P s →
    ∃ (d : ℕ) (γ : T.Z →* ((EuclideanSpace ℂ (Fin d)) ≃ₗᵢ[ℂ] _)) (o : EuclideanSpace ℂ (Fin d)),
      (∀ a, Continuous (fun z => γ z a)) ∧
      ∀ (p), p ∈ s.good → ∀ e z, Tangent T p e z → ∀ j : ℤ, z.1.toAdd = j * logPrime p →
        ⟪o, γ z o⟫_ℂ = s.rho p j

private theorem eval_bot {R : Arith} {v : R.Place} (e : v.Eval) (X : R.C) :
    e.len (⊥ : Sb X).obj = 0 := by
  let Y := (⊥ : Sb X).obj
  have h : IsZeroA Y := IsZeroA.iff_elements.mpr fun x =>
    (Sb.incl_monic _).eq_zero.mp ((⊥ : Sb X).incl_mem x)
  by_cases hy : v.IsLocal Y
  · have s : ShortExactA (aid Y) (aid Y) :=
      ⟨(IsoA.refl _).hom_monic,
        fun x => ⟨fun _ => ⟨x, by simp⟩, fun _ => h.all_eq_zero _⟩, (IsoA.refl _).hom_epic⟩
    exact add_left_cancel ((e.len_exact hy s).symm.trans (add_zero _).symm)
  · exact e.len_off hy

theorem Weight.of_result (h : Result) : Weight := by
  intro B _ _ T _ s vs cg out
  obtain ⟨d, M, σ, L, q, τ, comp, unit, span, supp, klaw, tow, probe, cheap, lens⟩ := out
  have := vs.prob
  have : CompactSpace M := isCompact_iff_compactSpace.mp comp
  let c : Pulse B.P M (EuclideanSpace ℂ (Fin d)) L :=
    ⟨s.good, Subtype.val, τ, σ, q, fun p _ => s.rho p 1⟩
  have k : Continuous (fun a : M × M => c.K a.1 a.2) :=
    (continuous_subtype_val.comp continuous_fst).inner (𝕜 := ℂ)
      (continuous_subtype_val.comp continuous_snd)
  have law : c.law = s.μ := by
    let := (tow.valid 0).prob
    rw [c.law_eq_map k]
    exact klaw
  have bound : ∀ p e j, c.Bound p e j {s.rho p j} := by
    intro p e j n X Y r hr
    let m := (c.τ n).lensPair B.P p r X Y
    have meas : MeasurableSet {a : M × M | c.K a.1 a.2 ∉ ({s.rho p j} : Set ℂ)} :=
      (measurableSet_singleton (s.rho p j)).compl.preimage k.measurable
    have eq : ∀ᵐ a ∂m.law, c.K a.1 a.2 ∈ ({s.rho p j} : Set ℂ) :=
      lens n p j X Y r hr
    rw [m.ae_law] at eq
    rw [(m.cell_eq_bot_iff meas).mpr eq, eval_bot]
  have vc : c.Valid :=
    { tow with
      cofinite := cg
      horizon := fun a b hab => by
        simpa only [c, Signal.primes, integral_const, probReal_univ, one_smul, mul_one] using
          vs.horizon a b hab (fun _ => 1) continuous_const ⟨1, by simp⟩
      continuous := continuous_subtype_val
      injective := Subtype.val_injective
      norm := fun x => unit _ x.2
      span := (congrArg (Submodule.span ℂ) Subtype.range_coe).trans span
      support := supp
      probe := probe
      cheap := cheap
      meas := fun _ _ => measurable_const
      plus := fun p e => bound p e _
      minus := by
        intro p e n X Y r hr
        rw [show conj (c.ρ p e) = s.rho p (-1) from (vs.symmetric p hr.mem 1).symm]
        exact bound p e (-1) n hr
      iid := by
        intro a b hab f hf hb
        rw [law]
        simpa only [c, Signal.primes, integral_const, probReal_univ, one_smul] using
          (vs.horizon a b hab f hf hb).mono_left probe.large }
  obtain ⟨γ, o, cont, _, hok⟩ := h T c vc
  exact ⟨d, γ, o.val, cont, fun p hp e z hz j hj =>
    hok p hp e z hz j hj _ isClosed_singleton (bound p e j)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
