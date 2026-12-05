module

public import OAI.Yamabe.Continuation.ParameterFamily
public import OAI.Yamabe.Gauge.AffineAction
public import Mathlib.Topology.Maps.Proper.Basic

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Continuation
open Gauge Manifolds

/-- A path problem on one stratum; we work on the quotient of `U`. -/
structure EquationLayer (I : Type) where
  G : Type
  [gGroup : Group G]
  [gTop : TopologicalSpace G]
  [gSpace : Space G]
  [gLie : LieGroup G]
  X : Type
  [xAdd : NormedAddCommGroup X]
  [xMod : NormedSpace ℝ X]
  [xCplt : CompleteSpace X]
  Y : Type
  [yAdd : NormedAddCommGroup Y]
  [yMod : NormedSpace ℝ Y]
  [yCplt : CompleteSpace Y]
  a : AffineAction G X
  b : SmoothRepresentation G Y
  d : ℤ
  f : ℝ → X → Y
  probe : I → ℝ → X → Y
  U : Set X

namespace EquationLayer
attribute [instance] gGroup gTop gSpace gLie xAdd xMod xCplt yAdd yMod yCplt

variable {I : Type} (l : EquationLayer I)

/-- Virtual dimension with time parameter, no forcing parameters. -/
def index : ℤ := l.d + 1

/-- Equation in layer, at stage and parameter. -/
def eval (s : ParameterStage I) (p : s.parameters) (x : l.X) : l.Y :=
  l.f (s.time p) x + ∑ i, s.weight i p • l.probe (s.labels i) (s.time p) x

/-- Configuration quotient restricted to `U`. -/
abbrev Configuration : Type := ↥(l.a.orbitProjection '' l.U)

def Solution (s : ParameterStage I) (p : s.parameters) (q : l.Configuration) : Prop :=
  ∃ x ∈ l.U, l.a.orbitProjection x = q.val ∧ l.eval s p x = 0

abbrev SolutionOrbit (s : ParameterStage I) : Type :=
  {v : s.parameters × l.Configuration // l.Solution s v.1 v.2}

/-- Regularity with all parameters allowed (also defined away from solutions). -/
def Regular (s : ParameterStage I) (p : s.parameters) (q : l.Configuration) : Prop :=
  ∃ x ∈ l.U, l.a.orbitProjection x = q.val ∧
    Function.Surjective (fderiv ℝ (Function.uncurry (l.eval s)) (p, x))

abbrev RegularSolution (s : ParameterStage I) : Type :=
  {v : s.parameters × l.Configuration // l.Solution s v.1 v.2 ∧ l.Regular s v.1 v.2}

/-- Solutions in `U`, time parameter only. -/
def roots (t : ℝ) : Set l.X :=
  {x | x ∈ l.U ∧ l.f t x = 0}

variable (s : ParameterStage I)

theorem eval_zero : l.eval s 0 = l.f 0 := by
  ext x
  simp [eval]

theorem eval_e : l.eval s s.e = l.f 1 := by
  ext x
  simp [eval, ParameterStage.time_e, ParameterStage.weight_e]

variable {J : Type} [Fintype J] (j : J → I)

theorem eval_extend (p : s.parameters) (q : J → ℝ) (x : l.X) :
    l.eval (s.extend j) (p, q) x =
      l.eval s p x + ∑ i, q i • l.probe (j i) (s.time p) x := by
  unfold eval
  rw [add_assoc]
  exact congrArg (l.f (s.time p) x + ·) (Fintype.sum_sum_type
    (fun i : s.L ⊕ J =>
      (s.extend j).weight i (p, q) • l.probe ((s.extend j).labels i) (s.time p) x))

theorem eval_extend_zero (p : s.parameters) :
    l.eval (s.extend j) (p, 0) = l.eval s p := by
  ext x
  rw [eval_extend]
  simp

theorem solution_extend_zero (p : s.parameters) (q : l.Configuration) :
    l.Solution (s.extend j) (p, 0) q ↔ l.Solution s p q := by
  simp only [Solution, eval_extend_zero]

end EquationLayer

open Topology TopologicalSpace

/-- Countably many layer problems on a common parameter set.
Observations topologize the compactification of their union. -/
structure LayerFamily (I : Type) where
  layer : ℕ → EquationLayer I
  W : Type
  [topW : TopologicalSpace W]
  observations : (k : ℕ) → (layer k).Configuration → W

namespace LayerFamily
attribute [instance] topW

variable {I : Type} (S : LayerFamily I)

/-- Solutions across all strata, forming a coarse compactification. -/
structure SolutionSpace (s : ParameterStage I) where
  p : s.parameters
  k : ℕ
  x : (S.layer k).Configuration
  isSol : (S.layer k).Solution s p x

/-- Inclusion of a layer. -/
def j (k : ℕ) (s : ParameterStage I) : (S.layer k).SolutionOrbit s → S.SolutionSpace s :=
  fun v => ⟨v.val.1, k, v.val.2, v.property⟩

/-- Read off parameters and observations. This defines the topology on `Z`. -/
def SolutionSpace.observe {S : LayerFamily I} {s : ParameterStage I} (z : S.SolutionSpace s) :
    s.parameters × S.W :=
  (z.p, S.observations z.k z.x)

instance (s : ParameterStage I) : TopologicalSpace (S.SolutionSpace s) :=
  induced SolutionSpace.observe inferInstance

/-- Topological assumptions at each stage. -/
structure ProperFamily (s : ParameterStage I) : Prop where
  metrizable : MetrizableSpace (S.SolutionSpace s)
  proper : IsProperMap (SolutionSpace.p : S.SolutionSpace s → s.parameters)
  upper : ∀ k, IsOpen {z : S.SolutionSpace s | z.k ≤ k}
  embedding : ∀ k, IsEmbedding (S.j k s)

variable {S} {s : ParameterStage I}

theorem isInducing_read : IsInducing (SolutionSpace.observe : S.SolutionSpace s → _) := ⟨rfl⟩

theorem continuous_p : Continuous (SolutionSpace.p : S.SolutionSpace s → _) :=
  isInducing_read.continuous.fst

theorem ProperFamily.locallyCompactSpace (h : S.ProperFamily s) : LocallyCompactSpace
    (S.SolutionSpace s) := by
  let := h.metrizable
  have : WeaklyLocallyCompactSpace (S.SolutionSpace s) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨K, hc, hn⟩ := exists_compact_mem_nhds z.p
    exact ⟨_, h.proper.isCompact_preimage hc, h.proper.continuous.continuousAt hn⟩
  infer_instance

def SolutionSpace.reg (z : S.SolutionSpace s) : Prop :=
  (S.layer z.k).Regular s z.p z.x

/-- Read a solution's orbit in a specified stratum. -/
def SolutionSpace.cfg (z : S.SolutionSpace s) {k : ℕ} (h : z.k = k) : (S.layer k).Configuration :=
  h ▸ z.x

theorem SolutionSpace.solution_config (z : S.SolutionSpace s) {k : ℕ} (h : z.k = k) :
    (S.layer k).Solution s z.p (z.cfg h) := by subst k; exact z.isSol

theorem SolutionSpace.reg_config (z : S.SolutionSpace s) {k : ℕ} (h : z.k = k) :
    (S.layer k).Regular s z.p (z.cfg h) ↔ z.reg := by subst k; rfl

def SolutionSpace.sol (z : S.SolutionSpace s) {k : ℕ} (h : z.k = k) : (S.layer k).SolutionOrbit s :=
  ⟨(z.p, z.cfg h), z.solution_config h⟩

theorem SolutionSpace.j_sol (z : S.SolutionSpace s) {k : ℕ} (h : z.k = k) :
    S.j k s (z.sol h) = z := by subst k; rfl

/-- Extensionality at fixed stratum. -/
theorem SolutionSpace.eq_of_config_eq {k : ℕ} {z z' : S.SolutionSpace s} (hz : z.k = k)
    (hz' : z'.k = k)
    (hp : z.p = z'.p) (hx : z.cfg hz = z'.cfg hz') : z = z' := by
  rw [← z.j_sol hz, ← z'.j_sol hz']
  exact congrArg _ (Subtype.ext (Prod.ext hp hx))

theorem ProperFamily.isEmbedding_sol (h : S.ProperFamily s) {X : Type} [TopologicalSpace X]
    (k : ℕ) (f : X → S.SolutionSpace s) (hf : IsEmbedding f) (hk : ∀ x, (f x).k = k) :
    IsEmbedding (fun x => (f x).sol (hk x)) := by
  apply (h.embedding k).of_comp_iff.mp
  suffices S.j k s ∘ (fun x => (f x).sol (hk x)) = f by rwa [this]
  exact funext fun x => SolutionSpace.j_sol ..

/-- Embedding the stratum into the parameter × configuration space. -/
theorem ProperFamily.isEmbedding_config (h : S.ProperFamily s) (k : ℕ) :
    IsEmbedding (fun z : { z : S.SolutionSpace s // z.k = k } => (z.val.p, z.val.cfg z.property)) :=
  .comp IsEmbedding.subtypeVal (h.isEmbedding_sol k _ .subtypeVal Subtype.property)

variable (S) (s)

/-- Regular locus in stratum k. -/
abbrev M (k : ℕ) : Type :=
  {z : S.SolutionSpace s // z.k = k ∧ z.reg}

/-- The map to the parameter × full configuration quotient,
used to give the regular locus oriented charts. -/
def pq (k : ℕ) (z : S.M s k) : s.parameters × (S.layer k).a.OrbitSpace :=
  (z.val.p, z.val.cfg z.property.1)

/-- Inclusion of regular solutions. -/
def jr (k : ℕ) (v : (S.layer k).RegularSolution s) : S.M s k :=
  ⟨S.j k s ⟨v.val, v.property.1⟩, rfl, v.property.2⟩

variable {S} {s}

theorem ProperFamily.continuous_jr (h : S.ProperFamily s) (k : ℕ) :
    Continuous (S.jr s k) := by
  apply Continuous.subtype_mk
  exact (h.embedding k).continuous.comp
    (continuous_subtype_val.subtype_mk (fun v : (S.layer k).RegularSolution s => v.property.1))

theorem ProperFamily.isEmbedding_pq (h : S.ProperFamily s) (k : ℕ) :
    IsEmbedding (S.pq s k) :=
  (.comp (.prodMap .id .subtypeVal)
    (.comp .subtypeVal
      (h.isEmbedding_sol k _ .subtypeVal (fun z : S.M s k => z.property.1))))

section Enlarge

variable {J : Type} [Fintype J] (j : J → I)

/-- Pass to a larger stage via zero section. -/
def enlarge (z : S.SolutionSpace s) : S.SolutionSpace (s.extend j) :=
  ⟨(z.p, 0), z.k, z.x, (EquationLayer.solution_extend_zero ..).mpr z.isSol⟩

theorem config_enlarge (z : S.SolutionSpace s) {k : ℕ} (h : z.k = k) :
    (enlarge j z).cfg h = z.cfg h := by subst k; rfl

theorem range_enlarge :
    Set.range (enlarge (S := S) (s := s) j) = {z | z.p.2 = 0} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    rfl
  · rintro ⟨⟨p, q⟩, k, x, hx⟩ (rfl : q = 0)
    exact ⟨⟨p, k, x, (EquationLayer.solution_extend_zero _ s j _ _).mp hx⟩, rfl⟩

theorem isEmbedding_enlarge :
    IsEmbedding (enlarge (S := S) (s := s) j) := by
  constructor
  · apply isInducing_read.of_comp_iff.mp
    have he : IsEmbedding (fun p : s.parameters => ((p, 0) : (s.extend j).parameters)) :=
      IsEmbedding.of_comp (continuous_id.prodMk continuous_const) continuous_fst .id
    exact (he.prodMap .id).isInducing.comp isInducing_read
  · rintro ⟨p, k, x, hx⟩ ⟨p', k', x', hx'⟩ h
    cases h
    rfl

end Enlarge
end LayerFamily
end Yamabe.Continuation

end

end

end OAI
