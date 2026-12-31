module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import OAI.NumberTheory.Langlands.MatLie.Graph
public import OAI.Analysis.Langlands.Frobenius
import OAI.NumberTheory.Langlands.Matrix.Frobenius

/-!
# Constructing a realization of `LieAlg`
-/

open Filter Topology

noncomputable section
namespace OAI.NumberTheory.Langlands.MatLie

variable {G : Type*} [Group G] [TopologicalSpace G]
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius in
private abbrev matInner (n : ℕ) : InnerProductSpace ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstance

open scoped Analysis.Langlands.Frobenius

public abbrev Emb.lin (S : Emb G) : LinEmb G S.Mat :=
  ⟨S.ρ, S.embedding⟩

private lemma good [IsMatrixLie G] (S : Emb G)
    (h : (∃ T : Emb G, T.Unitary) → S.Unitary) : ∃ A : Model G, A.Good := by
  let : InnerProductSpace ℝ S.Mat := matInner _
  let p := S.lin.tangent
  let L : LieSubalgebra ℝ S.Mat :=
    { p with lie_mem' := fun hx hy ↦ S.lin.flow_bracket hx hy }
  let : LieRing p := inferInstanceAs (LieRing L)
  let : LieAlgebra ℝ p := inferInstanceAs (LieAlgebra ℝ L)
  have he (x : p) : ∃ g, S.ρ g = NormedSpace.exp (x : S.Mat) :=
    S.lin.exp_mem x.2
  choose f hf using he
  let A : Model G :=
    { V := p
      add_lie := add_lie
      lie_add := lie_add
      lie_self := lie_self
      leibniz_lie := leibniz_lie
      lie_smul := lie_smul
      exp := f }
  let R : Realization f :=
    { S with
      d := L.incl
      inj := Subtype.val_injective
      surj := fun {x} hx ↦ ⟨⟨x, hx⟩, rfl⟩
      exp_eq := hf }
  exact ⟨A, R, fun _ ↦ rfl, h⟩

variable (G) in
public abbrev Realizes := Realization (LieAlg.exp (G := G))

variable (G) in
public lemma exists_preferred [IsMatrixLie G] :
    ∃ R : Realizes G, (∀ x, ‖R.d x‖ = ‖x‖) ∧
      ((∃ S : Emb G, S.Unitary) → R.toEmb.Unitary) := by
  apply chosen_good
  by_cases h : ∃ S : Emb G, S.Unitary
  · obtain ⟨S, hS⟩ := h
    exact good S (fun _ ↦ hS)
  · obtain ⟨n, r, e⟩ := IsMatrixLie.embedding (G := G)
    exact good ⟨n, r, e⟩ (fun h' ↦ (h h').elim)

variable (G) in
public def realization [IsMatrixLie G] : Realizes G :=
  (exists_preferred G).choose

public section

namespace Realization

variable (R : Realizes G)

lemma exp_eq_smul (t : ℝ) (x : LieAlg G) :
    R.ρ (LieAlg.exp (t • x)) = NormedSpace.exp (t • R.d x) := by
  rw [R.exp_eq, map_smul]

abbrev D : LieAlg G →L[ℝ] R.toEmb.Mat :=
  R.d.toLinearMap.toContinuousLinearMap

lemma continuous_d : Continuous R.d := R.D.continuous

lemma exists_left :
    ∃ P : R.toEmb.Mat →L[ℝ] LieAlg G, ∀ x, P (R.d x) = x := by
  obtain ⟨L, e⟩ := R.d.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr R.inj)
  exact ⟨L.toContinuousLinearMap, fun x ↦ LinearMap.congr_fun e x⟩

lemma embedding_d : IsEmbedding R.d :=
  (LinearMap.isClosedEmbedding_of_injective (f := R.d.toLinearMap)
    (LinearMap.ker_eq_bot.mpr R.inj)).isEmbedding

lemma commute_d {x y : LieAlg G} (h : ⁅x,y⁆ = 0) : Commute (R.d x) (R.d y) := by
  have e : ⁅R.d x, R.d y⁆ = 0 := by rw [← R.d.map_lie, h, map_zero]
  exact sub_eq_zero.mp e

end Realization

end

end OAI.NumberTheory.Langlands.MatLie
