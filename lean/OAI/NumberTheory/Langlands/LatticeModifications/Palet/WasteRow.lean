module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Waste
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Pile
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert.Bundle
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Wasted rank on bundled insertion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) {X Y Z : N}

open Supply Insert

variable {ι : Type} [Fintype ι] {A B P : ι → N} {E : N}
variable (p : ∀ i, Mor (P i) (B i ⊗ₒ E))

/-- Bundle of trims. -/
def strap : Mor (bipro P) (bipro B ⊗ₒ E) :=
  bipro.map p ≫ₐ (bipro.wrIso ..).inv

lemma incl_strap (i) :
    bipro.incl P i ≫ₐ strap p = p i ≫ₐ bipro.incl B i ▷ₐ E := by
  rw [strap, ← Mor.seq_assoc, bipro.incl_map, Mor.seq_assoc, bipro.incl_wrIso_inv]

lemma strap_proj (i) :
    strap p ≫ₐ bipro.proj B i ▷ₐ E = bipro.proj P i ≫ₐ p i := by
  rw [strap, Mor.seq_assoc, bipro.wrIso_inv_proj, bipro.map_proj]

lemma map_strap :
    G.map (strap p) ⊤ = G.stackCut fun i => G.map (p i) ⊤ :=
  ((G.piled_top (biproData P)).map (Q := (tRight E).mapBipro (biproData B))
    (strap p) p (incl_strap p) (strap_proj p)).value

lemma through_strap (v : Spigot (bipro P)) (i) :
    through (strap p) v.val ≫ₐ bipro.proj B i ▷ₐ _ =
      through (p i) (leg v i) := by
  calc
    _ = v.val ≫ₐ (strap p ≫ₐ bipro.proj B i ▷ₐ E) ▷ₐ _ ≫ₐ (tAssoc ..).hom := by
      unfold through
      strings
    _ = _ := by rw [strap_proj, wr_seq]; simp only [through, leg, Mor.seq_assoc]

variable {G}

lemma Market.loss_row [RotorKit.{0,0}] (h : G.Market) (f : ∀ i, Mor (A i ⊗ₒ B i) Z)
    {v : Spigot (bipro P)} (hv : v.Rotor G.rank) :
    G.counter.loss (row f (fun i => through (p i) (leg v i))) ≤
      G.waste (bundle f) (G.stackCut fun i => G.map (p i) ⊤) := by
  rw [← G.map_strap]
  apply le_trans _ (h.loss_one (bundle f) (strap p) hv)
  rw [one_bundle]
  simp only [through_strap]
  rw [Cost.loss, Cost.loss, h.meter.cost_pre (IsoA.hom_isIso _)]
  exact sub_le_sub (G.isRank.iso (bipro.wrIso ..)).ge le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
