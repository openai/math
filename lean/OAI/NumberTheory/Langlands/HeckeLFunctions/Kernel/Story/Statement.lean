module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Horizontal
public import OAI.NumberTheory.Langlands.HarmonicCoeff
public import OAI.NumberTheory.Langlands.Schatten.TC

/-!
# The family-of-graphs headline

Paper 3 §26
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Story

open CategoryTheory FundamentalCurve Forms CompactlySupported Permission PTensor Schatten _root_.MeasureTheory

variable {k : Type} [Field k] [Points k] {G : Ground} {H : Harmonic G.K}

section

variable {Z : Type} [TopologicalSpace Z] [Group Z]

/-- Square, with empty graph permissions. -/
abbrev blank (Z : Type) [TopologicalSpace Z] : Permission Z := pair ∅ isOpen_empty

/-- Motion. -/
abbrev translate (z : Z) : single Z ⟶ single Z :=
  ofLabel ⟨(0 : Fin 1), z⟩

/-- Projection. -/
abbrev projection (U : Set Z) (hU : IsOpen U) (i : Fin 2) : pair U hU ⟶ single Z :=
  ofLabel ⟨i, 1⟩

/-- Permission change on the square. -/
abbrev clearGraphs (U : Set Z) (hU : IsOpen U) : pair U hU ⟶ blank Z :=
  ⟨𝟙 _, (respect_iff _).mpr fun _ _ => False.elim⟩

/-- Diagonal into the blank square. -/
abbrev diagonal : single Z ⟶ blank Z :=
  ⟨Context.toFree (fun _ => ⟨(0 : Fin 1), 1⟩), (respect_iff _).mpr fun _ _ => False.elim⟩

end

section

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)

/-- The kernels. -/
abbrev Product := ∀ d : Fin 3, H.grade d.rev ⊗π[ℂ] H.grade d

/-- Pure tensor in one summand. -/
abbrev elementary (d : Fin 3) (u : H.grade d.rev) (v : H.grade d) : Product H :=
  Pi.single d (u ⊗πₜ[ℂ] v)

end

variable (A : Album k G H) (N : Harmonic.Cutoff)

/-- Actual hypercohomology. -/
abbrev Coh (P : Permission G.Z) :=
  Hyper.RingH (A.D P).J (A.music N P)

/-- An identification with (a given degree of) the top filtration,
including the quotient topology from `B`. -/
structure Identifies (P : Permission G.Z) (d : ℤ) {V : Type} [TopologicalSpace V]
    (f : V → Coh A N P) : Prop where
  inj : Function.Injective f
  top x : x ∈ H.top N (A.trial P) (A.D P).J d ↔ ∃ v, f v = x
  quotient : ∃ q : (H.B N P.n).gr.piece d → V, Topology.IsQuotientMap q ∧
    ∀ x, f (q x) = (A.score N P).base (A.D P).J x

variable (g : ∀ P, (A.trial P).Good (A.D P).J)

/-- Chern class of the graph with profile `b`. -/
abbrev graph (U : Set G.Z) (hU : IsOpen U) (b : CcOnC U) : Coh A N (pair U hU) :=
  H.c₁ N (g _) ((pair U hU).graphC G.Pt PairIdx.two b)

variable (degree : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ)

/-- The projective kernel theorem for the square. -/
structure Square [G.DivPull] [HaveOmega k]
    (curve : ∀ d : Fin 3, H.grade d →ₗ[ℂ] Coh A N (single G.Z))
    (box : ∀ U hU, Product H →ₗ[ℂ] Coh A N (pair U hU))
    (pairing : ∀ d : Fin 3, H.grade d.rev ≃L[ℂ] StrongDual ℂ (H.grade d))
    (operator : Product H ≃L[ℂ] (∀ d, TC ℂ (H.grade d) (H.grade d)))
    (average : C_c(G.Z, ℂ) → ∀ d, H.grade d →L[ℂ] H.grade d) : Prop where
  -- Unary cohomology in each grade
  curve_top d : Identifies A N (single G.Z) d.val (curve d)
  curve_unit : curve 0 (1 : ℂ) = 1
  curve_form (x : H) :
    curve 1 x = (A.score N (single G.Z)).base (A.D _).J (H.formB N (0 : Fin 1) x)
  orientation f :
    H.c₁ N (g _) ((single G.Z).unaryC _ (0 : Fin 1) f) = curve 2 (degree f)
  motion d (z : G.Z) x :
    A.moveH N (translate z) (curve d x) = curve d ((H.grade d).ρ z⁻¹ x)

  -- External product and the projective norm
  box_top U hU : Identifies A N (pair U hU) 2 (box U hU)
  external U hU d u v :
    box U hU (elementary H d u v) =
      A.moveH N (projection U hU 0) (curve d.rev u) * A.moveH N (projection U hU 1) (curve d v)
  change U hU t : A.moveH N (clearGraphs U hU) (box ∅ isOpen_empty t) = box U hU t

  -- Kernel pairing, action and trace
  cup d x u : curve d x * curve d.rev u = curve 2 (pairing d u x)
  rankOne d u v x : (operator (elementary H d u v) d).val x = pairing d u x • v
  other d u v e : e ≠ d → (operator (elementary H d u v) e).val = 0
  supertrace t :
    A.moveH N diagonal (box ∅ isOpen_empty t) =
      curve 2 (∑ d : Fin 3, (-1 : ℂ)^d.val * trace (operator t d).val)

  -- Graph class ⇔ average
  integrable (b : C_c(G.Z, ℂ)) d x :
    Integrable (fun z => b z • (H.grade d).ρ z⁻¹ x) (TimeGroup.kappa G.K)
  integral b d x :
    average b d x = ∫ z, b z • (H.grade d).ρ z⁻¹ x ∂(TimeGroup.kappa G.K)
  criterion U hU (b : CcOnC U) :
    (∃ t, graph A N g U hU b = box U hU t) ↔ ∀ d, IsTraceClass (average b d)
  action U hU (b : CcOnC U) t :
    graph A N g U hU b = box U hU t → ∀ d, (operator t d).val = average b d

/-- All inputs supplied. -/
def Headline (A : Album k G H) (degree : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∃ (_ : G.DivPull) (_ : HaveOmega k) (g : ∀ P, (A.trial P).Good (A.D P).J),
    ∀ N, ∃ curve box pairing operator average,
      Square A N g degree curve box pairing operator average

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Story
