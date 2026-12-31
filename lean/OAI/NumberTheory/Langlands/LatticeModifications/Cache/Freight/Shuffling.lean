module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib.RibTape
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray

/-! Swarm and robustness under canonical rebracketings. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine Tide

variable {s : PIT.Station I} {p q : Batch M.N} (d : Rib p q)

include d in
theorem swarm_back {x} (h : Swarm s x q) : Swarm s x p := by
  have w (i j) : word ((p i).term j) = word ((q i).term ((d i).reindex j)) :=
    congrArg undeg ((d i).degree j)
  have e : p.use = q.use := by
    funext i
    apply le_antisymm
    · exact p.use_subset i fun j => by rw [w]; exact q.subset_use ..
    · refine q.use_subset i ?_
      rintro j
      obtain ⟨k,rfl⟩ := (d i).reindex.surjective j
      rw [← w]
      exact p.subset_use ..
  refine ⟨⟨?_, e.symm ▸ h.allowed, e.symm ▸ h.spare⟩, h.white, ?_⟩
  · obtain ⟨y,n,g⟩ := h.width
    refine ⟨y,n, ?_⟩
    filter_upwards [g] with i g j
    dsimp only
    rw [w, (d i).degree j]
    exact g _
  · obtain ⟨t,k⟩ := h.markers
    refine ⟨t, ?_⟩
    filter_upwards [k] with i ⟨m,a,b⟩
    refine ⟨fun j => m ((d i).reindex j), fun j => ?_, le_trans (le_of_eq ?_) b⟩
    · rw [w]
      exact a _
    · rw [← (d i).reindex.sum_comp (fun j =>
          (M.bench i).rank ((q i).term j).aux * (s.s i).unit (m j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(M.bench i).rank_eq ((M.bench i).F.iso ((d i).iso j))]

variable {p' q' : Batch M.N} (d' : Rib p' q') {f : Tape M p p'} {g : Tape M q q'}
variable {L : Lamps M}

theorem neutral_shuffle (b : ∀ i, (L i).Good)
    (e : d.band.seq g = f.seq d'.band) :
    Tape.Neutral s L f ↔ Tape.Neutral s L g :=
  Tape.neutral_perm _ _ b d d' (congrFun (congrArg Tape.val e))

theorem hardy_back (b : ∀ i, (L i).Good)
    (e : d.band.seq g = f.seq d'.band) (h : Hardy s L g) :
    Hardy s L f := by
  obtain ⟨A,a,h⟩ := h
  refine ⟨A,a, fun k m E u =>
    (neutral_shuffle (d.wr _) (d'.wr _) b ?_).mpr (h k m E u)⟩
  rw [d.band_wr, d'.band_wr, ← Tape.wr_seq, ← Tape.wr_seq, e]

