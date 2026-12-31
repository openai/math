module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Beam
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Beam.Valid.BeamScore
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.RankLaws
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Validity gives laws of wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Beam.Valid

open scoped Ac ENNReal
open FundamentalCurve Filter Topology TimeGroup

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {X Y Z : C}

variable {b : S.Beam} (h : b.Valid)
include h

variable [S.sys.Attained]

omit h in
private theorem complete_graph (f : ℕ → S.A X Y)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, S.rank (f m - f n) ≤ ε) :
    ∃ g, Tendsto (fun n => S.graph (f n)) atTop (𝓝 (S.graph g)) := by
  have cu : CauchySeq (fun n => S.graph (f n)) := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨N, hN⟩ := hc (ε/3) (by positivity)
    refine ⟨N, fun m hm => ?_⟩
    rw [S.dist_graph]; linarith [hN m hm N le_rfl]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete cu
  let := RankMetric.topologicalLattice (S.Cut (bip X Y))
  have v : Tendsto (fun _ : ℕ => S.vertical X Y) atTop (𝓝 (S.vertical X Y)) :=
    tendsto_const_nhds
  have a := hp.inf_nhds v
  have e := hp.sup_nhds v
  simp only [S.graph_inf, S.graph_sup] at a e
  obtain ⟨g, rfl⟩ := S.exists_arrow (tendsto_nhds_unique a tendsto_const_nhds)
    (tendsto_nhds_unique e tendsto_const_nhds)
  exact ⟨_, hp⟩

private lemma complete (r : ℝ) (f : ℕ → S.A X Y)
    (hb : ∀ n, b.rat (f n) ∧ b.height (f n) ≤ r)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, S.rank (f m - f n) ≤ ε) :
    ∃ g, b.rat g ∧ b.height g ≤ r ∧
      Tendsto (fun n => S.rank (f n - g)) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ := complete_graph f hc
  refine ⟨g, ?_⟩
  rw [← and_assoc]
  refine ⟨?_, rank_tendsto hg⟩
  have hr := le_trans ENNReal.toReal_nonneg (hb 0).2
  let U := Ultrafilter.of (atTop (α := ℕ))
  have tend : Tendsto (fun n => b.cost (f n)) U (𝓝 (limUnder U (fun n => b.cost (f n)))) :=
    (U.map _).le_nhds_lim
  exact (b.le_iff hr).mp ((h.lsc U (hg.mono_left (Ultrafilter.of_le _))).trans
    (le_of_tendsto' tend (fun n => (b.le_iff hr).mpr (hb n))))

variable {k : Type} [Field k] (k₀ : Scalars C k)

omit h [S.sys.Attained] in
private lemma scalar (a : k) (X : (b.W k₀).C) :
    (b.W k₀).scalar a X = tScalar (C := S.cat) (S.i.map (k₀ a)) X :=
  S.i_scalar ..

omit h [S.sys.Attained] in
private lemma size (X : (b.W k₀).C) : (b.W k₀).size X = S.sys.mass X :=
  (b.dress k₀).size X

theorem laws : (b.W k₀).Laws where
  scores := h.scores
  seq := h.combo
  whisker Z hz := by
    rw [size] at *
    exact h.pres hz
  inverse := h.inverse
  tensorPair f g :=
    { rank := S.rank_tensor f g
      depth := fun p => isEmptyElim p
      q := fun {p} => isEmptyElim p }
  rank_full h₁ h₂ := S.rank_full _ (h₁.trans (size ..)) (h₂.trans (size ..))
  size_unit := (size k₀ (tUnit C)).trans S.sys.mass_unit
  size_bip X Y := by
    rw [size, size, size]; exact S.mass_bip X Y
  rank_map := S.rank_map
  complete_height := h.complete
  closed_strictAt p := isEmptyElim p
  clear_aid X := h.clear (S.i.map_aid X)
  clear_inl X Y := h.clear (S.i_inl X Y)
  clear_inr X Y := h.clear (S.i_inr X Y)
  clear_fst X Y := h.clear (S.i_fst X Y)
  clear_snd X Y := h.clear (S.i_snd X Y)
  clear_tAssoc X Y Z := h.clear (congrArg IsoA.hom (S.i_assoc X Y Z))
  clear_tBraid X Y := h.clear (congrArg IsoA.hom (S.i_braid X Y))
  clear_tLUnit X := h.clear (congrArg IsoA.hom (S.i_left X))
  clear_tRUnit X := h.clear (congrArg IsoA.hom (S.i_right X))
  clear_scalar a X := h.clear (g := tScalar (k₀ a) X) rfl
  scalar_nat a f := by rw [scalar, scalar]; exact tScalar_nat _ f
  scalar_one X := by
    change S.i.map (tScalar (k₀ 1) X) = _
    rw [map_one]
    exact (congrArg S.i.map (tScalar_aid _)).trans (S.i.map_aid _)
  scalar_add a d X := by erw [scalar, scalar, scalar, map_add, S.i.map_add, tScalar_add]
  scalar_mul a d X := by
    change S.i.map (tScalar (k₀ _) X) = _
    rw [map_mul]
    exact (congrArg S.i.map (tScalar_seq (k₀ d) (k₀ a) _)).trans (S.i.map_seq ..)
  scalar_whisker a X Y := by rw [scalar, scalar]; exact (tScalar_tensor_left ..).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Beam.Valid
