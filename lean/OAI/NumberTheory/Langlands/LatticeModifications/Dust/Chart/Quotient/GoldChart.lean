module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Gold
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.Spigot.SpigotMap
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star

/-!
# Gold by quotient
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.Quotient
open scoped Ac
open Mirror

variable {A : Gear}

private lemma star {X Y : A.N} {x : Spigot X}
    (hx : A.g.Star (tUnit _) ⊤ x)
    (q : Mor X Y) (h : ∃ s, s ≫ₐ q = aid _) :
    A.g.Star (tUnit _) ⊤ (Palet.jet x q) := by
  obtain ⟨s, hs⟩ := h
  have hh : A.c.map (q ▷ₐ tUnit _) ⊤ = ⊤ := by
    rw [eq_top_iff]
    have := A.c.map_mono (q ▷ₐ tUnit _) (show A.c.map (s ▷ₐ tUnit _) ⊤ ≤ ⊤ from le_top)
    rwa [← A.c.map_seq, ← wr_seq, hs, tMap_aid, A.c.map_aid] at this
  exact hh ▸ hx.jet q

variable [ChartKit] [SemiRotorKit.{0,0}]
  {K : Ac.{0}} [Tensor K] {m : Mill K Badge} {F : TFun K A.N}
  {g : Chart m F} {B : Badges}

theorem gold (hg : g.Quotient B) (hr : A.On)
    (hv : m.Valid B) (hot : m.Heated B)
    (hl : g.mill.Light A.c.rank B) :
    g.mill.Gold A B := by
  have duo : ∀ {H j}, H ⊆ B.powerset → j ∈ H →
      A.g.Star (tUnit _) ⊤ (g.mill.duo H j) := by
    intro H j sub hj
    have hhot := (hot H sub j hj).map F.toSTFun
    have p := star (Gadget.rotor_star hr.toReady ⟨hhot, hl H sub⟩) (g.db j)
    have sec : ∃ s, s ≫ₐ g.db j = aid _ := by
      have e := hg.split (Finset.mem_powerset.mp (sub hj))
      refine ⟨bip.map (g.base j).up (g.base j).up ≫ₐ (F.bipIso ..).inv, ?_⟩
      erw [db, Mor.seq_assoc, IsoA.inv_hom_seq, bip.map_seq_map]
      change (g.base j).up ≫ₐ g.π j = aid _ at e
      erw [e, bip.map_aid]
    specialize p sec
    simp only [Spigot.map, Palet.jet, Mor.seq_assoc] at p
    exact p
  refine ⟨hr, (ChartKit.law g B).mill hv hg, hl, duo, ?_⟩
  intro H j sub hj k
  apply star (duo sub hj) (g.mill.proj j k)
  cases k
  · exact ⟨bip.inl, bip.inl_fst _ _⟩
  · exact ⟨bip.inr, bip.inr_snd _ _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.Quotient
