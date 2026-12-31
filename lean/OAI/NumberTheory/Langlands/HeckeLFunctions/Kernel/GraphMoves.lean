module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Transverse
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Transport

/-!
# Kernel covariance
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

variable {H : Harmonic K} (g : Geometry H) [(land K).DivPull]
    {w : H.R 2}

include g

lemma Geometry.edge (p : PairIdx P.n) (b : CcOnC (P.perm p)) (h : H.KernelGraph b w) :
    H.Kernel (deg K) (P.graphC _ p b) (H.pullR (legs p.i p.j) w) := by
  let s : P ⟶ pair (P.perm p) (P.isOpen p) := ⟨legs p.i p.j, by
    rw [respect_iff]
    intro q z hz
    obtain rfl : q = PairIdx.two := @Subsingleton.elim (PairIdx 2) _ _ _
    rw [allowed_lt (show _ from p.lt)]
    change (1 : TimeGroup K)⁻¹ * (z * 1) ∈ P.perm p
    simpa only [inv_one, one_mul, mul_one] using (show z ∈ P.perm p from hz)⟩
  have hp := g.natural s ((H.kernel_graph_iff (deg K) (P.isOpen p) b w).2 h)
  have e : pullD s (squareD (P.isOpen p) b) = P.graphC _ p b := by
    obtain ⟨_,e⟩ := pullD_graph_lt s PairIdx.two b p.lt
    exact e.trans (congrArg (P.graphC _ p) (Subtype.ext (swing_one b.val)))
  change H.Kernel _ (pullD s (squareD (P.isOpen p) b)) _ at hp
  rw [e] at hp
  exact hp

variable (K) in
private abbrev board := pair (Set.univ : Set (TimeGroup K)) isOpen_univ

private abbrev full (b : C_c(TimeGroup K, ℂ)) : CcOnC (Set.univ : Set (TimeGroup K)) :=
  ⟨b, Set.subset_univ _⟩

variable {b : C_c(TimeGroup K, ℂ)}

lemma Geometry.move_swing (h : H.KernelGraph b w) (r s : TimeGroup K) :
    H.KernelGraph (swing r s b) (H.pullR (rotate r s) w) := by
  have h01 : (0 : Fin 2) < 1 := by decide
  let f : board K ⟶ board K := ⟨rotate r s, by
    rw [respect_iff]
    intro p z _
    obtain rfl : p = PairIdx.two := @Subsingleton.elim (PairIdx 2) _ _ _
    rw [allowed_lt (show _ from h01)]
    exact Set.mem_univ _⟩
  apply (H.kernel_graph_iff (deg K) isOpen_univ (full (swing r s b)) _).mp
  have hp := g.natural f ((H.kernel_graph_iff (deg K) isOpen_univ (full b) w).2 h)
  obtain ⟨_,e⟩ := pullD_graph_lt f PairIdx.two (full b) h01
  rw [e] at hp
  exact hp

lemma Geometry.move_checkGraph (h : H.KernelGraph b w) :
    H.KernelGraph (checkGraph b) (H.pullR (legs (1 : Fin 2) 0) w) := by
  have h01 : (0 : Fin 2) < 1 := by decide
  let f : board K ⟶ board K := ⟨legs (1 : Fin 2) 0, by
    rw [respect_iff]
    intro p z _
    obtain rfl : p = PairIdx.two := @Subsingleton.elim (PairIdx 2) _ _ _
    rw [allowed_gt (show _ from h01)]
    exact Set.mem_univ _⟩
  apply (H.kernel_graph_iff (deg K) isOpen_univ (full (checkGraph b)) _).mp
  have hp := g.natural f ((H.kernel_graph_iff (deg K) isOpen_univ (full b) w).2 h)
  obtain ⟨_,e⟩ := pullD_graph_gt f PairIdx.two (full b) h01
  have eq : pullD f ((board K).graphC _ PairIdx.two (full b)) =
      (board K).graphC _ PairIdx.two (full (checkGraph b)) :=
    e.trans (congrArg ((board K).graphC _ PairIdx.two)
      (Subtype.ext (congrArg checkGraph (swing_one b))))
  rw [eq] at hp
  exact hp


omit [(land K).DivPull] in
lemma Geometry.graph_linear [Nontrivial H] {A : Submodule ℂ C_c(TimeGroup K, ℂ)}
    (hst : ∀ b : A, Schatten.IsTraceClass (graphOp H b)) :
    ∃ c : A →ₗ[ℂ] (H.R 2), ∀ b : A, H.KernelGraph b (c b) := by
  choose f hf using fun b => (H.exists_kernelGraph_iff g.mixed _).2 (hst b)
  have h (b) := (H.kernel_graph_iff (deg K) isOpen_univ (full b.val) _).2 (hf b)
  refine ⟨⟨⟨f,fun b b' => ?_⟩,fun r b => ?_⟩, hf⟩
  · have p := (h b).add (h b')
    rw [← map_add] at p
    exact (h (b+b')).unique g.mixed p
  · have p := (h b).smul r
    rw [← map_smul] at p
    exact (h (r • b)).unique g.mixed p

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
