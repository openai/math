module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.LeagueWard
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Vested
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-! # Passing to the ward -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open DG CategoryTheory Lab Collapse _root_.Filter Topology

variable {σ I : Type} {L : Lab σ} {d : Direction L}
    (U : UFrame I) (T : I → Till d)

/-- Uniform vested with vanishing `δ`. -/
def Mature (x : ∀ i, (T i).home.C.Obj) :=
  ∃ K : ℝ, ∃ δ : I → ℝ, Tendsto δ U.f (𝓝 0) ∧
    ∀ᶠ i in U.f, (T i).Vested (x i) K (δ i)

namespace League

variable {U T} {dim} (l : League U T dim)
include l

private lemma bid_eq : ∀ᶠ i in U.f, ∀ x,
    ((hall U T).bid d.cone.base i x).m = (T i).spot.mass x := by
  filter_upwards [l.valid] with i h x
  erw [Catalog.bid_family,h.bench.fare_eq d.cone.base_mem]
  rfl

lemma bulk {x} (h : Mature U T x) :
    (hall U T).Bulk d.cone.base x := by
  obtain ⟨K,_,_,h⟩ := h
  refine ⟨⟨_,_,h.mono fun _ h => h.band⟩,K,?_⟩
  filter_upwards [h,l.bid_eq] with i hi e
  exact (e _).trans_le hi.mass

variable [BookLaw] [Price.InitialAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma mature_ward {x : (hall U T).bup.pre.Obj} (h : Mature U T x.1) :
    (arrow U T d.desk.top).Ward ((hall U T).bup.ob x) := by
  obtain ⟨K,δ,t,h⟩ := h
  have loss : Tendsto (fun i => (T i).loss (x.1 i)) U.f (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun i => K * δ i) U.f (𝓝 0) by simpa using t.const_mul K)
      (.of_forall fun i => (T i).spot.cost_nonneg _) (h.mono fun _ h => h.loss)
  let B := (hall U T).bup
  obtain ⟨y,f,⟨i,e⟩,a⟩ := l.lift d.desk.top x
  rw [Mark.Ward,← e]
  suffices IsIso (B.q.h.map f) by infer_instance
  have v : B.Valid := l.crew.stock.inPrint.valid
  let := v.pre_stable
  obtain ⟨z,_,b⟩ := B.pre.triCat.cone f
  refine (B.q.exact b).iso₁_iff.mpr <| v.verdier.isZero_iff.mpr ?_
  show (hall U T).Neg d.cone.base z.1
  refine loss.congr' ?_
  filter_upwards [a,l.bid_eq] with i ⟨j,e⟩ m
  erw [Till.loss, ← e,(T i).spot.cost_comp_iso,(T i).spot.cost_eq ((B.eval i).exact b)]
  exact (m _).symm

end League
end OAI.NumberTheory.Langlands.LatticeModifications.Till
