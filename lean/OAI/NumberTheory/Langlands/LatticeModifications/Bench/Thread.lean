module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.NSASpool

/-! # Threads (spool of benches) -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench

open Filter
open scoped Ac Topology

def spoolData (b : Bench) : SpoolData b.N where
  mass := b.rank
  nonneg := b.rank_nonneg
  add := b.rank_bip
  one := b.rank_unit
  mul := b.rank_tensor
  zero := by
    obtain ⟨x,h⟩ := b.has_rank 0 le_rfl
    have e := b.rank_eq (b.F.iso ((tLeft x).map_isZero (.zero _)).isoZero)
    change b.rank (x ⊗ₒ 0) = _ at e
    rw [← e,b.rank_tensor,h,zero_mul]

variable {I : Type} (U : UFrame I) (B : I → Bench)

/-- The tensor category of wires bounded in rank. -/
abbrev thread : Ac := U.spool fun i => (B i).spoolData

abbrev fiber (i) : TFun (thread U B) (B i).N := U.spoolEval _ i

abbrev weight : SpoolData (thread U B) := U.spoolMass _

variable {U B}

namespace Thread

abbrev wt (x : thread U B) : ℝ := (weight _ _).mass x

lemma tendsto (x : thread U B) :
    Tendsto (fun i => (B i).rank (x.1 i)) U.f (𝓝 (wt x)) :=
  U.tendsto_spoolMass _ x

lemma width (U : UFrame I) (B : I → Bench) (r : ℝ) (hr : 0 ≤ r) :
    ∃ x : thread U B, wt x = r := by
  choose w h using fun i => (B i).has_rank r hr
  let x : thread U B := ⟨w,r,Eventually.of_forall fun i => (h i).le⟩
  refine ⟨x,tendsto_nhds_unique (tendsto x) (tendsto_const_nhds.congr ?_)⟩
  exact fun i => (h i).symm

/-- Raw active arrows. -/
abbrev Arr (x y : thread U B) := ∀ i, (B i).Arr (x.1 i) (y.1 i)

/-- Passive arrows, read in the raw components. -/
def wire {x y : thread U B} (f : Mor x y) : Arr x y :=
  fun i => (B i).F.map ((fiber U B i).map f)

end Thread
end OAI.NumberTheory.Langlands.LatticeModifications.Bench
