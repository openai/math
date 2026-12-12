module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.MicrostateHeatCovariance
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MaxwellFactorization
public import OAI.NumberTheory.Transcendence.IteratedPeriods.GradedMatrixBands

/-!
# Heat on the Boolean cube

Heating along an axis decomposes into independent evolutions on its edges.
The resulting states remain products of Maxwell states. Alternating
unitary phases give the symmetry needed for the heat product formula.
-/


public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis OAI.Analysis.MatrixNorm Schanuel Schanuel.Microstates Matrix CAT Filter
open scoped Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {d : Microstates} [StateSpace.Facts] [Ready] [GLAction]

namespace BooleanCube

/-! ## Product states and cube decomposition -/

section

/-- Product Maxwell states. -/
@[expose] def maxwellProducts (d : Microstates) (ι : Type) [Finite ι] : Set (d.Pad ι) :=
  {x | Maxwell x} ∩ Set.range d.tensorScalars

omit [DecidableEq ι] [DecidableEq κ]

lemma isClosed_maxwellProducts : IsClosed (maxwellProducts d ι) :=
  d.isClosed_maxwell.inter isClosed_range_tensorScalars

lemma tensorScalars_mem_maxwellProducts {x : ι → d.Pad Unit} (h : ∀ i, Maxwell (x i)) :
    d.tensorScalars x ∈ maxwellProducts d ι :=
  ⟨(maxwell_tensorScalars_iff x).mpr h,x,rfl⟩

lemma reindex_mem_maxwellProducts (e : ι ≃ κ) {x : d.Pad ι} (h : x ∈ maxwellProducts d ι) :
    d.reindex e x ∈ maxwellProducts d κ := by
  obtain ⟨hx,w,rfl⟩ := h
  exact ⟨Maxwell.reindex hx e,_, (reindex_tensorScalars e w).symm⟩

lemma tensorFamily_mem_maxwellProducts {κ : ι → Type} [∀ i, Finite (κ i)] {x : ∀ i, d.Pad (κ i)}
    (h : ∀ i, x i ∈ maxwellProducts d (κ i)) :
    d.tensorFamily x ∈ maxwellProducts d (Sigma κ) := by
  refine ⟨(maxwell_tensorFamily_iff x).mpr (fun i => (h i).1), ?_⟩
  choose w hw using fun i => (h i).2
  exact ⟨fun p => w p.1 p.2, (tensorScalars_sigma _).trans (congrArg d.tensorFamily <| funext hw)⟩

end

section Vertices

variable {n : ℕ}

lemma slotGL_fixes_maxwellProducts {x : d.Pad (Vertex n)} (h : x ∈ maxwellProducts d (Vertex n)) (i : Fin n)
    {g} (hg : IsDiagonalPhase g) :
    d.gl (slotGL i g).val x = x := by
  obtain ⟨hx,w,rfl⟩ := h
  obtain ⟨a,b,rfl⟩ := hg
  rw [val_slotGL, val_diagonalPhases, slot_diagonal]
  refine (FixedByDiagonalUnitary.tensorScalars ((maxwell_tensorScalars_iff w).mp hx) ?_).eq
  intro v
  generalize v i = k
  fin_cases k <;> simp

/-- The product of the two states on an edge. -/
@[expose] noncomputable def edgeStates (x : Vertex n → d.Pad Unit) (i : Fin n) (e : Edge i) :
    d.Pad (Fin 2) :=
  d.tensorScalars fun k => x (edgeEndpointEquiv i ⟨e,k⟩)

lemma edgeStates_mem_maxwellProducts {x : Vertex n → d.Pad Unit} (h : ∀ v, Maxwell (x v))
    (i : Fin n) (e : Edge i) : edgeStates x i e ∈ maxwellProducts d (Fin 2) :=
  tensorScalars_mem_maxwellProducts fun _ => h _

omit [Ready] [GLAction]

lemma tensorScalars_eq_reindex_edgeStates (x : Vertex n → d.Pad Unit) (i : Fin n) :
    d.tensorScalars x = d.reindex (edgeEndpointEquiv i) (d.tensorFamily (edgeStates x i)) := by
  conv_lhs =>
    rw [← d.reindex_symm (edgeEndpointEquiv i).symm (d.tensorScalars x),
      reindex_tensorScalars, tensorScalars_sigma]
  rfl

lemma edgeStates_degree (x : Fin (n+1) → d.Pad Unit) (i : Fin n) (e : Edge i) :
    ∃ j, edgeStates (x ∘ degree) i e = ladderEdgePair x j := by
  obtain ⟨j,a,b⟩ := exists_degree_edge i e
  refine ⟨j, congrArg d.tensorScalars (funext fun k => ?_)⟩
  fin_cases k
  · exact congrArg x a
  · exact congrArg x b

lemma ladderEdgePair_degreePath (x : Vertex n → d.Pad Unit) (i : Fin n) :
    ∃ e, ladderEdgePair (x ∘ degreePath) i = edgeStates x i e := by
  obtain ⟨e,a,b⟩ := degreePath_step i
  refine ⟨e, congrArg d.tensorScalars (funext fun k => ?_)⟩
  fin_cases k
  · exact congrArg x a.symm
  · exact congrArg x b.symm

end Vertices

end BooleanCube

namespace BooleanCube

variable [HasExponentialWalkLimit]

/-- Heating with the two-coordinate raising matrix preserves the product structure. -/
lemma heat_raisingMatrix₂_mem_maxwellProducts {x : d.Pad (Fin 2)} (h : x ∈ maxwellProducts d (Fin 2)) (t : ℝ) :
    heat raisingMatrix₂ t x ∈ maxwellProducts d (Fin 2) := by
  have hm := maxwell_heat h.1 raisingMatrix₂ t
  obtain ⟨y,hy⟩ := exists_tensorScalars_eq_of_fixed_diagonalPhases hm (by
    intro a b
    rw [← heat_raisingMatrix₂_diagonalPhases]
    congr 1
    obtain ⟨hx,w,rfl⟩ := h
    exact tensorScalars_fixed_diagonalPhases ((maxwell_tensorScalars_iff w).mp hx) a b)
  exact ⟨hm,y,hy.symm⟩

variable {n : ℕ}

lemma heat_raisingAxis (i : Fin n) (x : Vertex n → d.Pad Unit) (t : ℝ) :
    heat (raisingAxis i) t (d.tensorScalars x) =
    d.reindex (edgeEndpointEquiv i) (d.tensorFamily (fun e => heat raisingMatrix₂ t (edgeStates x i e))) := by
  rw [tensorScalars_eq_reindex_edgeStates x i, heat_reindex, raisingAxis_blocks, heat_tensorFamily]

lemma heat_raisingAxis_mem_maxwellProducts {x : d.Pad (Vertex n)} (h : x ∈ maxwellProducts d (Vertex n)) (i : Fin n) (t : ℝ) :
    heat (raisingAxis i) t x ∈ maxwellProducts d (Vertex n) := by
  obtain ⟨hx,v,rfl⟩ := h
  rw [heat_raisingAxis]
  apply reindex_mem_maxwellProducts
  apply tensorFamily_mem_maxwellProducts
  intro e
  exact heat_raisingMatrix₂_mem_maxwellProducts (edgeStates_mem_maxwellProducts ((maxwell_tensorScalars_iff v).mp hx) i e) t

/-! ## Alternating unitary phases -/

/-- Alternating phases identify the two heat generators on products of Maxwell states. -/
lemma heat_sub_add_of_parityDecomposition {g : ι → Fin (n+1)} {A B : Matrix ι ι ℂ}
    (h : ParityDecomposition g A B) {x : d.Pad ι} (hx : x ∈ maxwellProducts d ι)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    heat (A-B) a (heat (A+B) b x) = heat (A+B) (a+b) x := by
  let q (i) := Complex.I ^ (g i).val
  have fx : FixedByDiagonalUnitary x q := by
    obtain ⟨hm,w,rfl⟩ := hx
    exact FixedByDiagonalUnitary.tensorScalars ((maxwell_tensorScalars_iff w).mp hm) (by simp [q])
  let θ : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have f (t : ℝ) : FixedByDiagonalUnitary (heat (A+B) t x) q :=
    ⟨fx.norm_eq, by rw [← heat_intertwine fx.inverts θ h.quarter, fx.eq]⟩
  have r (t : ℝ) := (f t).alternating (maxwell_heat hx.1 _ _)
  rw [← (r b).eq, heat_rotate (r b).inverts h.flip,
    ← heat_add _ ha hb, (r (a+b)).eq]

end BooleanCube

end OAI.NumberTheory.Transcendence.IteratedPeriods
