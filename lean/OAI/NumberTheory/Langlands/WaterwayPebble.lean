module
public import OAI.NumberTheory.Langlands.Reservoir.River.Rock
import OAI.NumberTheory.Langlands.Wires.PeriodOps
import OAI.NumberTheory.Langlands.BenchLiberate

public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace Cloud

open LatticeModifications

variable (A : Cloud) [QLinear A.C]

lemma passive_period (d : ℝ) :
    ∃ x : A.bench.N, A.bench.rank x = 1 ∧
      ∃ g : Mor x x, A.center.W.Period (A.center.W.wire.map g) d := by
  let X := tUnit A.bench.N
  obtain ⟨f, hf⟩ := A.center.W.exists_period X d
  obtain ⟨E, u, e, _, g, r⟩ := Bench.HasSpread.one A.bench_maximal.hasSpread A.bench.S.bank_top
    (A.bench.s.supports_top (X := X) (Y := X) f)
  refine ⟨_, by rw [A.bench.rank_tensor, e, A.bench.rank_unit, mul_one], g, ?_⟩
  let k : IsoA (A.center.W.wire X) (A.center.W.wire (X ⊗ₒ E)) := A.bench.A.addIso u X
  exact (congrArg (fun v => A.center.W.Period (X := X ⊗ₒ E) (Y := X ⊗ₒ E) v d) r).mpr
    ((hf.seq_iso k.hom_isIso).iso_seq k.inv_isIso)

end Cloud

namespace Reservoir.River

open LatticeModifications Bench Filter
variable {I : Type} (R : River I) (U : UFrame I)

lemma hard_rock (d : ℝ) :
    ∃ a : R.thread U, ∃ g : Mor a a, R.Rock U g d ∧
      ∀ i, (R.bench i).rank (a.1 i) = 1 ∧ (R.P i).W.Period (Thread.wire g i) d := by
  choose x hx f hf using fun i => (R.A i).passive_period d
  let a : R.thread U := ⟨x, 1, .of_forall fun i => (hx i).le⟩
  let g := U.feedMor R.P a a f
  have r : Thread.wt a = 1 := tendsto_nhds_unique (Thread.tendsto a)
    (tendsto_const_nhds.congr' (.of_forall fun i => (hx i).symm))
  exact ⟨a, g, ⟨r, r, .of_forall hf⟩, fun i => ⟨hx i, hf i⟩⟩

lemma rock (d : ℝ) : ∃ a : R.thread U, ∃ g : Mor a a, R.Rock U g d := by
  obtain ⟨a, g, h, _⟩ := R.hard_rock U d
  exact ⟨a, g, h⟩

variable {R U} {a b c : R.thread U} {f : Mor a b} {g : Mor b c} {d e : ℝ}

lemma Rock.seq (hf : R.Rock U f d) (hg : R.Rock U g e) (hd : 0 ≤ d) (he : 0 ≤ e) :
    R.Rock U (f ≫ₐ g) (d+e) := by
  refine ⟨hf.wt₁, hg.wt₂, (hf.annual.and hg.annual).mono fun i p => ?_⟩
  erw [(fiber ..).map_seq, AF.map_seq]
  exact p.1.seq p.2 hd he

lemma Rock.aid (ha : Thread.wt a = 1) : R.Rock U (aid a) 0 := by
  refine ⟨ha, ha, .of_forall fun i => Wires.period_of_iso ?_⟩
  erw [(fiber ..).map_aid, AF.map_aid]
  exact .aid _

end Reservoir.River
end OAI.NumberTheory.Langlands
