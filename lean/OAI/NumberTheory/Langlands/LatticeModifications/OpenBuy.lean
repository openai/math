module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Bought
public import OAI.NumberTheory.Langlands.Spigot.SpigotMap
import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Receipts for plain moves

Rank-one raw rotors issued through split epimorphisms always pass the
uncharged purchase test.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Mirror
open scoped Ac

namespace Palet

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  {G : Palet N C} {Y Y' P F : N} {p : Mor P (Y ⊗ₒ F)} {x : Spigot Y}

lemma Reads.post (h : G.Reads F p x) (f : Mor Y Y') :
    G.Reads F (p ≫ₐ f ▷ₐ F) (x.post f) := by
  obtain ⟨w, r, D, d, i, j, h⟩ := h
  refine ⟨w, r, D, d, i, j, ?_⟩
  have hf := tAssoc_inv_nat f (aid F) (aid (w.carrier ⊗ₒ D))
  rw [tMap_aid] at hf
  simp only [Spigot.post, Mor.seq_assoc]
  rw [raₐ% wr_seq_wl, ← raₐ% wl_seq_wr, hf, raₐ% h, wr_seq]

lemma split_wr_top (G : Palet N C) {f : Mor Y Y'} (hf : ∃ g, g ≫ₐ f = aid _) (F : N) :
    G.map (f ▷ₐ F) ⊤ = ⊤ := by
  obtain ⟨g, hg⟩ := hf
  apply top_unique
  calc
    _ = G.map (f ▷ₐ F) (G.map (g ▷ₐ F) ⊤) := by
      rw [← map_seq, ← wr_seq, hg, tMap_aid, map_aid]
    _ ≤ _ := Mor.push_mono _ le_top

end Palet

namespace Custodian

variable {g : Gear} {Y Y' : g.N} {L : Shelf g.c} {x : Spigot Y}

lemma Bought.post_rotor (r : x.Rotor g.c.rank) {f : Mor Y Y'} (s : ∃ j, j ≫ₐ f = aid _) :
    Bought L ⊤ (x.post f) := by
  obtain ⟨p, u, h⟩ := Palet.reads_unit r (tLUnit _)
  rw [Bought, g.c.wr_top]
  refine ⟨L.top _, g.c.unit_rank, tUnit _, Y, g.c.unit_rank,
    (p ≫ₐ f ▷ₐ _ ) ≫ₐ (tAssoc ..).inv, .inl trivial, ?_, ?_⟩
  · rw [g.c.wr_top, g.c.map_seq, g.c.map_seq, g.c.map_top u,
      g.c.split_wr_top s, g.c.map_top (IsoA.inv_isIso _)]
  · rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    exact h.post _

end Custodian
end OAI.NumberTheory.Langlands.LatticeModifications
