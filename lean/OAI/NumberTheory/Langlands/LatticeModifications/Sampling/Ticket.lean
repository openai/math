module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RootRate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw

/-! Tickets at a root and transversals -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Topology.Langlands
open AG Space Wall Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}
variable {D : Setting R} {r : Reading D O}
variable {p : PlaqueRoot D.plaques} {x : RootPt Y (baseAlg R.k)}

lemma ticket_compact [S.OrbitLaw] (x : RootPt Y (baseAlg R.k)) :
    IsCO x.stabilizer := by
  have ho : IsOpen (x.stabilizer : Set R.JAll) := by
    obtain ⟨U,o,n,g⟩ := OrbitLaw.deep x.badge O.level
    refine x.stabilizer.isOpen_of_mem_nhds (Filter.mem_of_superset (o.mem_nhds n) ?_)
    intro j hj
    obtain ⟨a,h,e,b⟩ := g j hj
    refine ⟨a,h,RootPt.ext e ?_⟩
    symm
    exact (Y.act.act_congr b rfl).trans (Y.act.act_one x.pt)
  exact ⟨(OrbitLaw.stabilizer x.badge).isCompact.of_isClosed_subset
    (x.stabilizer.isClosed_of_isOpen ho) x.stabilizer_le, ho⟩

lemma exists_ticket [S.OrbitLaw] (r : Reading D O) (x : RootPt Y (baseAlg R.k)) :
    ∃ p, IsTicket r p x := by
  have h := x.event_clopen r
  obtain ⟨c,o⟩ := ticket_compact x
  refine ⟨⟨_,c,o,_,D.plaques.diagram_preimage_mem h, ?_⟩,
    rfl,D.plaques.extend_preimage_diagram h⟩
  intro j hj
  ext d
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, D.plaques.diagram_smul,
    ← Set.mem_preimage, x.fixed_event r j hj]

namespace IsTicket

lemma mem_occ (h : IsTicket r p x) (j : R.JAll) (d : D.Stone) :
    j ∈ p.occ d ↔ d ∈ (j • x).event r := by
  rw [PlaqueRoot.occ, h.2, Set.mem_preimage, x.mem_event_smul]

lemma meets (h : IsTicket r p x) {d : D.Stone} {e} (m : p.Meets d e)
    (y : RootPt Y (baseAlg R.k)) (hy : d ∈ y.event r)
    (j : R.JAll) (a : S.Actor ⊤ (baseAlg R.k)) (ha : a.Fits 0)
    (g : j • x = y.act a ha) :
    ∃ k ∈ e, k ∈ p.occ d ∧ ∃ b h, k • x = y.act b h := by
  have hj : j ∈ p.occ d := by rwa [h.mem_occ, g, y.event_act]
  obtain ⟨k,hk,hke⟩ := m j hj
  refine ⟨_,hke,p.mul_mem_occ hj hk, ?_⟩
  rw [h.1] at hk
  obtain ⟨b,hb,g'⟩ := hk
  exact ⟨b*a,hb.mul ha, by rw [mul_smul, g', ← RootPt.act_smul, g, RootPt.act_mul]⟩

end IsTicket
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
