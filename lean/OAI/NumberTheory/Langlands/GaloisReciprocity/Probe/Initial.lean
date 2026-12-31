module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Data
public import OAI.NumberTheory.Langlands.StepFunctions
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Two-list probes: initial predicates and incidence form
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open scoped ComplexConjugate
open NumberField Filter

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}

/-- Mask split at a prime; use all localizations. -/
def Split (S : OpenSubgroup (AbsGal ℚ)) (q : ℕ) [Fact q.Prime] : Prop :=
  ∀ α : ClosureHom ℚ ℚ_[q], ∀ g, α.galMap g ∈ S

/-- Localize into a split mask. -/
def Split.loc {q : ℕ} [Fact q.Prime] (h : Split S q)
    (α : ClosureHom ℚ ℚ_[q]) : Gp q →ₜ* S where
  toMonoidHom := α.galMap.toMonoidHom.codRestrict S (h α)
  continuous_toFun := α.galMap.continuous.subtype_mk _

/-- Arch chord. -/
def Chord (c : S) : Prop :=
  ∃ σ : AlgClosure ℚ →+* ℂ, ComplexEmbedding.IsConj σ (c : AbsGal ℚ)

namespace ProbeData

variable (d : ProbeData ι S)

/-- Equal two-list pairing with the given trace assignment. We always transport the
equality itself over `ι`, not any complex topology. -/
def Incidence (g g' : S) (t : d.I ⊕ d.J → ℂ) : Prop :=
  ∑ i, conj (d.x g i) * d.x g' i * (t (.inl i) / (d.V (.inl i)).dim) =
  ∑ j, conj (d.y g j) * d.y g' j * (t (.inr j) / (d.V (.inr j)).dim)

/-- Vectors invariant by left translation by h. -/
def Invar (h : S) : Prop :=
  (∀ g, d.x (h*g) = d.x g) ∧ ∀ g, d.y (h*g) = d.y g

/-- Initial conditions (before HT). -/
structure Basic : Prop where
  normal : S.toSubgroup.Normal
  split : Split S ℓ
  simple i : (d.V i).Simple
  continuous i : (d.V i).IsContinuous
  lc_x : IsLocallyConstant d.x
  lc_y : IsLocallyConstant d.y
  alg_x g i : IsAlgebraic ℚ (d.x g i)
  alg_y g j : IsAlgebraic ℚ (d.y g j)
  unit_x g : ∑ i, ‖d.x g i‖ ^ 2 = 1
  unit_y g : ∑ j, ‖d.y g j‖ ^ 2 = 1
  chord_invar {c : S} : Chord c → d.Invar c
  chord {c : S} : Chord c → ∀ g, d.Incidence g g (fun i => ι ((d.V i).char c))

end ProbeData

structure Pulse.Basic (p : Pulse) : Prop where
  D_pos : 0 < p.D
  step : Step p.a
  nonneg : ∀ s, 0 ≤ p.a s
  support : Function.support p.a ⊆ Set.Ioc 0 p.D

def Modulation.Invar (m : Modulation S) (h : S) : Prop :=
  ∀ g, m.b (h*g) = m.b g

structure Modulation.Basic (m : Modulation S) : Prop extends m.toPulse.Basic where
  lc : IsLocallyConstant m.b
  chord_invar {c : S} : Chord c → m.Invar c
  cofinite : ∀ᶠ q in cofinite, m.toll q = .ordinary 0

structure Mark.Basic (M : Mark S) : Prop where
  normal : M.N.toSubgroup.Normal
  le : M.N ≤ S
  l_pos : 0 < M.l
  n_pos : 0 < M.n
  tax_nonneg g : 0 ≤ M.tax g
  tax_lc : IsLocallyConstant M.tax
  tax_invar {h : S} : (h : AbsGal ℚ) ∈ M.N → ∀ g, M.tax (h*g) = M.tax g

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
