module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Tracer
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.Langlands.Plaque.GeoPi

/-!
# Label quorum

The label plaques bear a canonical invariant mean: integrate
on the automorphic quotient. Here we express this as a linear
map on locally constant functions on Stone labels (so in particular
on simple functions of finite plaque observations).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL _root_.MeasureTheory MulOpposite
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p) (I : Type) [Fintype I] [DecidableEq I]

local notation "D" => (I → AutoSpace S.n F)
local notation "G" => l.geometry.pi I
local notation "X" => Wall.Setting.Stone (l.setting I)

public abbrev ballot : D → X :=
  letI := (l.setting I).action
  (l.setting I).plaques.diagram

local notation "diag" => l.ballot I

open Classical in
public def «trace» : (l.setting I).Trace :=
  if h : ∀ f : LocallyConstant X ℝ, Integrable (fun d : D ↦ f (diag d)) (G).μ then
    { toFun := fun f ↦ ∫ d, f (diag d) ∂(G).μ
      map_add' f g := integral_add (h f) (h g)
      map_smul' c f := integral_smul c (fun d ↦ f (diag d)) }
  else 0

variable [HaveLocale]

public lemma diagram_integrable (f : LocallyConstant X ℝ) :
    Integrable (fun d : D ↦ f (diag d)) (G).μ := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) I
  have ok := l.geometry_OK.pi I
  have hf : Measurable (fun d : D ↦ f (diag d)) := by
    intro s _
    exact ((ok.matches.large _).mp ((G).plaques.diagram_preimage_mem
      (show IsClopen (f ⁻¹' s) from
        ⟨isOpen_compl_iff.mp (f.isLocallyConstant sᶜ), f.isLocallyConstant s⟩))).measurableSet
  have := ok.prob
  obtain ⟨C,hC⟩ := (isCompact_range f.continuous.norm).bddAbove
  exact .of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun d ↦ hC (Set.mem_range_self _))

public lemma trace_apply (f : LocallyConstant X ℝ) :
    l.trace I f = ∫ d, f (diag d) ∂(G).μ := by
  rw [«trace», dite_eq_left (l.diagram_integrable I)]
  rfl

public lemma trace_average : (l.setting I).Average (l.trace I) := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) I
  have ok := l.geometry_OK.pi I
  have := ok.prob
  refine { nonneg := ?_, invariant := ?_, total := ?_ }
  · intro f h
    rw [trace_apply]
    exact integral_nonneg fun d ↦ h _
  · intro f g j h
    have eq (d : D) : f (diag d) = g (diag (op j • d)) := by
      rw [h]
      exact congrArg g ((G).plaques.diagram_smul d (op j)).symm
    simp_rw [trace_apply, eq]
    have m := ok.smul_measure j
    rw [← integral_map (f := fun d ↦ g (diag d)) m.measurable.aemeasurable, m.map_eq]
    rw [m.map_eq]
    exact (l.diagram_integrable I g).aestronglyMeasurable
  · rw [trace_apply]
    change (∫ _ : D, (1 : ℝ) ∂(G).μ) = 1
    simp

public lemma trace_amount (s : Set D) :
    letI := (l.setting I).action
    s ∈ (l.setting I).plaques.large →
      ∀ f : LocallyConstant X ℝ, (∀ d, f (diag d) = s.indicator (fun _ ↦ 1) d) →
      l.trace I f = (l.setting I).plaques.μ s := by
  intro hs f e
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) I
  have ok := l.geometry_OK.pi I
  rw [trace_apply, integral_congr_ae (Filter.Eventually.of_forall e),
    integral_indicator (((ok.matches.large s).mp hs).measurableSet), setIntegral_const]
  simpa using (ok.matches.μ s).symm

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
