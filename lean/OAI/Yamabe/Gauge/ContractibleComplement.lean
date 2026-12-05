module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.EMetricSpace.Paracompact

namespace OAI

/-!
# A contractible complement

To contract an open subset U in a separable Banach space obtained
by deleting finitely many closed subspaces of infinite codimension:

* choose a countably generated dense subspace S;
* choose v outside each bad subspace plus S, by Baire;
* approximate the identity on U by a continuous map into S,
  close enough for a straight-line homotopy in U;
* continue by straight lines to v, which stay in U by choice of v.

Used for configurations with two spinor projections nonvanishing
(as sections).
-/

open Set Filter TopologicalSpace Metric Module
open scoped Topology unitInterval

namespace Yamabe.Gauge

section Contract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Many independent continuous tests vanishing on `K`. -/
private def ManyTests (K : Submodule ℝ E) : Prop :=
  ∀ n : ℕ, ∃ T : E →L[ℝ] (Fin n → ℝ),
    Function.Surjective T ∧ ∀ x ∈ K, T x = 0

private theorem ManyTests.thin {K : Submodule ℝ E} (h : ManyTests K)
    (M : Submodule ℝ E) [FiniteDimensional ℝ M] :
    IsNowhereDense (↑(K ⊔ M) : Set E) := by
  obtain ⟨T, hs, hK⟩ := h (finrank ℝ M + 1)
  let N := M.map T.toLinearMap
  let P := N.comap T.toLinearMap
  have hle : K ⊔ M ≤ P := by
    refine sup_le ?_ ?_
    · intro x hx
      change T x ∈ N
      rw [hK x hx]
      exact N.zero_mem
    · exact Submodule.le_comap_map _ _
  apply IsNowhereDense.mono (s := (P : Set E)) hle
  have hc : IsClosed (P : Set E) := N.closed_of_finiteDimensional.preimage T.continuous
  rw [IsNowhereDense, hc.closure_eq, ← not_nonempty_iff_eq_empty]
  intro hinter
  have htop := P.eq_top_of_nonempty_interior' hinter
  have htop' : N = ⊤ := by
    refine top_unique ?_
    intro y _
    obtain ⟨x, rfl⟩ := hs y
    change x ∈ P
    rw [htop]
    exact Submodule.mem_top
  have : finrank ℝ N ≤ finrank ℝ M := Submodule.finrank_map_le _ _
  rw [htop'] at this
  simp at this

variable {ι : Type}

private theorem exists_avoids [CompleteSpace E] [SeparableSpace E]
    [Countable ι] (K : ι → Submodule ℝ E) (h : ∀ i, ManyTests (K i)) :
    ∃ S : Submodule ℝ E, Dense (S : Set E) ∧
      ∃ v : E, ∀ i, v ∉ K i ⊔ S := by
  let M (n : ℕ) := Submodule.span ℝ (denseSeq E '' Iic n)
  have hm : Monotone M := fun _ _ hab =>
    Submodule.span_mono (image_mono (Iic_subset_Iic.mpr hab))
  refine ⟨⨆ n, M n, ?_, ?_⟩
  · apply (denseRange_denseSeq E).mono
    rintro _ ⟨n, rfl⟩
    exact le_iSup M n (Submodule.subset_span (mem_image_of_mem _ self_mem_Iic))
  have hsmall : IsMeagre (⋃ i, ⋃ n, (↑(K i ⊔ M n) : Set E)) := by
    refine isMeagre_iUnion fun i => isMeagre_iUnion fun n => ?_
    have : FiniteDimensional ℝ (M n) :=
      FiniteDimensional.span_of_finite _ ((finite_Iic n).image _)
    exact ((h i).thin (M n)).isMeagre
  obtain ⟨v, hv⟩ := (dense_of_mem_residual hsmall).nonempty
  refine ⟨v, fun i hvi => hv (mem_iUnion.mpr ⟨i, ?_⟩)⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hvi
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed M hm.directed_le).mp hy
  exact mem_iUnion.mpr ⟨n, Submodule.add_mem_sup hx hn⟩

private theorem linear_homotopic {U : Set E} (f g : C(U, U))
    (h : ∀ x : U, ∀ t : I, (1 - (t : ℝ)) • (f x : E) + (t : ℝ) • (g x : E) ∈ U) :
    f.Homotopic g :=
  ⟨{ toFun := fun tx => ⟨_, h tx.2 tx.1⟩
     continuous_toFun := by fun_prop
     map_zero_left := fun x => Subtype.ext (by simp)
     map_one_left := fun x => Subtype.ext (by simp) }⟩

private theorem exists_homotopic_dense {U : Set E} (ho : IsOpen U) (hne : Uᶜ.Nonempty)
    {S : Submodule ℝ E} (hS : Dense (S : Set E)) :
    ∃ f : C(U, U), (ContinuousMap.id U).Homotopic f ∧ ∀ x : U, (f x : E) ∈ S := by
  have hr (x : U) : 0 < infDist (x : E) Uᶜ :=
    (ho.isClosed_compl.notMem_iff_infDist_pos hne).mp (fun h => h x.property)
  let T (x : U) := (S : Set E) ∩ ball (x : E) (infDist (x : E) Uᶜ)
  have hconv (x) : Convex ℝ (T x) := S.convex.inter (convex_ball _ _)
  have hloc (x : U) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ T y := by
    obtain ⟨c, hc, hc'⟩ := hS.exists_mem_open isOpen_ball
      ⟨(x : E), mem_ball_self (hr x)⟩
    refine ⟨c, ?_⟩
    have : IsOpen {y : U | dist c (y : E) < infDist (y : E) Uᶜ} :=
      isOpen_lt (continuous_const.dist continuous_subtype_val)
        ((continuous_infDist_pt _).comp continuous_subtype_val)
    exact (this.eventually_mem hc').mono fun _ hy => ⟨hc, hy⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hloc
  have hgU (x) : g x ∈ U := ball_infDist_compl_subset (hg x).2
  let f : C(U, U) := ⟨fun x => ⟨g x, hgU x⟩, by fun_prop⟩
  refine ⟨f, linear_homotopic _ _ (fun x t => ?_), fun x => (hg x).1⟩
  exact ball_infDist_compl_subset ((convex_ball _ _)
    (mem_ball_self (hr x)) (hg x).2 (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _))

/-- The complement of countably many subspaces, each of infinite
codimension (witnessed by continuous tests), is contractible if it is open. -/
private theorem contractible_complement [CompleteSpace E] [SeparableSpace E]
    [Countable ι] [Nonempty ι] {U : Set E}
    (ho : IsOpen U) (K : ι → Submodule ℝ E)
    (hm : ∀ x, x ∈ U ↔ ∀ i, x ∉ K i) (hK : ∀ i, ManyTests (K i)) :
    ContractibleSpace U := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : Uᶜ.Nonempty := ⟨0, fun h => (hm 0).mp h i₀ ((K i₀).zero_mem)⟩
  obtain ⟨S, hS, v, hv⟩ := exists_avoids K hK
  obtain ⟨f, hh, hf⟩ := exists_homotopic_dense ho hne hS
  have hvU : v ∈ U := (hm v).mpr fun i hi => hv i (Submodule.mem_sup_left hi)
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨v, hvU⟩, hh.trans (linear_homotopic _ _ fun x t => ?_)⟩
  change (1 - (t : ℝ)) • (f x : E) + (t : ℝ) • v ∈ U
  by_cases ht : (t : ℝ) = 0
  · simp [ht]
  refine (hm _).mpr fun i hi => hv i (((K i ⊔ S : Submodule ℝ E).smul_mem_iff ht).mp ?_)
  exact Submodule.mem_sup.mpr
    ⟨_, hi, _, S.neg_mem (S.smul_mem (1 - (t : ℝ)) (hf x)), add_neg_cancel_comm _ _⟩

/-- Pointwise linear evaluations with arbitrarily localized spikes. -/
private theorem manyTests_eval {X F : Type} [TopologicalSpace X] [T1Space X] [Infinite X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ev : X → E →L[ℝ] F)
    (h : ∀ (x : X) (u : Set X), u ∈ 𝓝 x →
      ∃ b : E, ev x b ≠ 0 ∧ ∀ y ∉ u, ev y b = 0) :
    ManyTests (⨅ x, (ev x).ker) := by
  intro n
  let j : Fin n ↪ X := (Fin.valEmbedding).trans (Infinite.natEmbedding X)
  have hspike (i : Fin n) :
      ∃ (b : E) (l : F →L[ℝ] ℝ), l (ev (j i) b) ≠ 0 ∧ ∀ k ≠ i, ev (j k) b = 0 := by
    let s := j '' {i}ᶜ
    have hs : s.Finite := (toFinite _).image _
    have hi : j i ∉ s := by
      rintro ⟨k, hk, hki⟩
      exact hk (j.injective hki)
    obtain ⟨b, hb, hb'⟩ := h (j i) sᶜ (hs.isClosed.isOpen_compl.mem_nhds hi)
    obtain ⟨l, _, hl⟩ := exists_dual_vector'' ℝ (ev (j i) b)
    refine ⟨b, l, ?_, fun k hk => hb' _ fun h' => h' ⟨k, hk, rfl⟩⟩
    simpa [hl]
  choose b l hb hb' using hspike
  let q (i) := (l i).comp (ev (j i))
  refine ⟨ContinuousLinearMap.pi q, ?_, ?_⟩
  · intro a
    refine ⟨∑ k, (a k / q k (b k)) • b k, ?_⟩
    funext i
    change q i (∑ k, _) = a i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul, div_mul_cancel₀]
      exact hb i
    · intro k _ hki
      simp [q, hb' k i hki.symm]
    · simp
  · intro v hv
    funext i
    have : ev (j i) v = 0 := (Submodule.mem_iInf _).mp hv (j i)
    simp [q, this]

/-- Two nonvanishing conditions, tested by evaluations indexed by points of
an infinite space. Each condition separately has arbitrarily localized
witnesses; hence the set where both hold is contractible (assuming open). -/
public theorem contractible_two_eval [CompleteSpace E] [SeparableSpace E]
    {X F G : Type} [TopologicalSpace X] [T1Space X] [Infinite X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (f : X → E →L[ℝ] F) (g : X → E →L[ℝ] G)
    (hm : ∀ b, b ∈ U ↔ (∃ x, f x b ≠ 0) ∧ (∃ x, g x b ≠ 0))
    (hf : ∀ (x : X) (u : Set X), u ∈ 𝓝 x →
      ∃ b : E, f x b ≠ 0 ∧ ∀ y ∉ u, f y b = 0)
    (hg : ∀ (x : X) (u : Set X), u ∈ 𝓝 x →
      ∃ b : E, g x b ≠ 0 ∧ ∀ y ∉ u, g y b = 0)
    (ho : IsOpen U) : ContractibleSpace U := by
  apply contractible_complement ho
    (cond · (⨅ x, (g x).ker) (⨅ x, (f x).ker))
  · intro b
    simp [hm, Submodule.mem_iInf]
  · rintro (_ | _)
    · exact manyTests_eval f hf
    · exact manyTests_eval g hg

end Contract
end Yamabe.Gauge

end OAI
