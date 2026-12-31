module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChainEdge
public import OAI.NumberTheory.Langlands.LatticeModifications.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.RedPair
public import OAI.NumberTheory.Langlands.AG.BK.Functor

/-! # Panel filtration -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
    (n : ℕ) {E : Type}

abbrev latSpace.residue (e : E) : Bund (latSpace p k n E) :=
  ⟨_,(hasRank_red p k n e).isBundle⟩

lemma latSpace.residue_pull {X : Space k} [PerfectLocal p X]
    (f : X ⟶ latSpace p k n E) (e : E) :
    BK.pull f (BK.cl (residue p k n e)) = (lat.family (f ≫ pi.π _ e)).redBK := by
  rw [BK.pull_cl]
  exact BK.iso (lat.reductionIso (f ≫ pi.π _ e)).symm

namespace chain

variable {n} [Finite E]
namespace panel
variable (s : Step n E)

abbrev floor : QC (chain p k [s]) :=
  ((low p k s).quot _ (down ..).shrink_le).val

lemma floor_rank : (floor p k s).HasRank (n - s.grRank) :=
  ((down ..).reverse s.grRank_le).hasRank

abbrev top : Bund (chain p k [s]) :=
  ⟨_,(quotient_rank p k s).isBundle⟩
abbrev bottom : Bund (chain p k [s]) :=
  ⟨_,(floor_rank p k s).isBundle⟩

lemma top_add_bottom : BK.cl (top p k s) + BK.cl (bottom p k s) =
    BK.pull (src ..) (BK.cl (latSpace.residue p k n s.factor)) := by
  rw [latSpace.residue_pull]
  exact (down ..).cost_add ((down ..).reverse s.grRank_le) _

lemma red (e : E) :
    BK.pull (tgt p k [s]) (BK.cl (latSpace.residue p k n e)) =
    BK.pull (src ..) (BK.cl (latSpace.residue p k n e)) := by
  rw [latSpace.residue_pull,latSpace.residue_pull]
  by_cases h : e = s.factor
  · subst e
    rw [show lat.family (src .. ≫ pi.π _ s.factor) = high p k s from rfl,
      (down ..).redBK s.grRank_le]
    obtain ⟨d,hd⟩ : ∃ d : ℕ, s.grShift = d := by
      unfold Step.grShift; split
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    rw [low,hd,GhostSystem.Lat.redBK_shrink]
  · rw [show tgt .. ≫ pi.π _ e = src p k [s] ≫ pi.π _ e from
      Space.hom_ext fun _ x => (x.edge_single.inactive e h).symm]

end panel

variable (w : List (Step n E))

lemma vertex_red (i : ℕ) (e : E) :
    BK.pull (vertex p k w i) (BK.cl (latSpace.residue p k n e)) =
    BK.pull (src ..) (BK.cl (latSpace.residue p k n e)) := by
  induction i with
  | zero => rw [vertex_zero]
  | succ i ih =>
    rw [← ih]
    by_cases h : i < w.length
    · rw [← edge_tgt p k w ⟨i,h⟩, BK.pull_comp, panel.red, ← BK.pull_comp,edge_src]
    · rw [vertex_last _ (by omega),vertex_last i (by omega)]

lemma edge_red (i : Fin w.length) :
    BK.pull (edge p k w i)
      (BK.cl (panel.top p k (w.get i)) + BK.cl (panel.bottom p k (w.get i))) =
    BK.pull (src ..) (BK.cl (latSpace.residue p k n (w.get i).factor)) := by
  rw [panel.top_add_bottom, ← BK.pull_comp,edge_src,vertex_red]

end OAI.NumberTheory.Langlands.LatticeModifications.chain

