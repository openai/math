module

public import OAI.NumberTheory.Langlands.Twine
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Dominance of composites

Independent carrier products preserve the price preorder. We allow
arbitrary electrodes in the payoff (i.e. input and output cuts).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {X Y Z P Q : N}
variable (G : Palet N C) (f : Mor (X ⊗ₒ Y) Z) (x : Spigot X) (y : Spigot Y)
    (A : G.Cut P) (g : Mor (P ⊗ₒ Z) Q) (B : G.Cut Q)

/-- Fix the left multiplier and probe the right one. -/
def withLeft : Mor ((P ⊗ₒ x.carrier) ⊗ₒ Y) (Q ⊗ₒ x.carrier) :=
  let h : Mor (x.carrier ⊗ₒ Y) (Z ⊗ₒ x.carrier) :=
    x.val ▷ₐ Y ≫ₐ (tAssoc ..).hom ≫ₐ X ◁ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv ≫ₐ
      f ▷ₐ x.carrier
  (tAssoc ..).hom ≫ₐ plug h g

theorem fee_withLeft :
    G.fee (Spigot.twine f x y) A g B =
      G.fee y (G.wr A x.carrier) (withLeft f x g) (G.wr B x.carrier) := by
  symm
  apply (G.assoc_wr_wr A x.carrier y.carrier).cost (G.assoc_wr_wr ..)
  simp only [plug, withLeft, Spigot.twine, swim]
  strings

theorem fee_comm :
    G.fee (Spigot.twine f x y) A g B =
      G.fee (Spigot.twine ((tBraid ..).hom ≫ₐ f) y x) A g B := by
  have h := (tBraid x.carrier y.carrier).hom_isIso
  apply (G.wl_wr A h).cost (G.wl_wr B h)
  simp only [plug, Spigot.twine, swim]
  strings

variable {G x y}

theorem Beats.twine {x' y'} (hx : G.Beats x x') (hy : G.Beats y y') :
    G.Beats (Spigot.twine f x y) (Spigot.twine f x' y') where
  rank := by
    simp only [Spigot.twine, G.isRank.tensor, hx.rank, hy.rank, mul_one]
  rank' := by
    simp only [Spigot.twine, G.isRank.tensor, hx.rank', hy.rank', mul_one]
  le A g B := by
    apply le_trans (b := G.fee (Spigot.twine f x' y) A g B)
    · rw [fee_withLeft, fee_withLeft]
      apply hy.le
    · rw [fee_comm, fee_comm _ _ x, fee_withLeft, fee_withLeft]
      apply hx.le


variable (x y)
variable {R : N}

/-- Stage on a combined battery. -/
def stage (E : N) (i : IsoA E (x.carrier ⊗ₒ y.carrier)) (h : Mor (P ⊗ₒ X) R) :
    Mor (P ⊗ₒ E) (R ⊗ₒ E) :=
  P ◁ₐ i.hom ≫ₐ (tAssoc ..).inv ≫ₐ plug x.val h ▷ₐ y.carrier ≫ₐ
    (tAssoc ..).hom ≫ₐ R ◁ₐ i.inv

variable (G)

theorem cost_stage (E : N) (i : IsoA E (x.carrier ⊗ₒ y.carrier)) (h : Mor (P ⊗ₒ X) R)
    (L : G.Cut R) :
    G.cost (G.wr A _) (stage x y E i h) (G.wr L _) = G.fee x A h L * G.rank y.carrier := by
  rw [fee, ← cost_wr]
  apply ((G.wl_wr A i.hom_isIso).seq (G.assoc_wr_wr ..).inv).cost
    ((G.wl_wr L i.hom_isIso).seq (G.assoc_wr_wr ..).inv)
  simp only [stage, Mor.seq_assoc]
  rw [← raₐ% wl_seq, IsoA.inv_hom, tMap_aid, Mor.aid_seq, IsoA.hom_inv, Mor.seq_aid]

theorem plug_twine (h : Mor (P ⊗ₒ X) R) (k : Mor (R ⊗ₒ Y) Q)
    (sq : h ▷ₐ Y ≫ₐ k = (tAssoc ..).hom ≫ₐ P ◁ₐ f ≫ₐ g) :
    plug (Spigot.twine f x y).val g =
      stage x y _ (.refl _) h ≫ₐ stage y x _ (tBraid ..) k := by
  let b := plug
    (x.val ⊗ₐ y.val ≫ₐ swim (aid _) _ _)
    ((tAssoc P X Y).inv)
  calc
    _ = b ≫ₐ ((tAssoc ..).hom ≫ₐ P ◁ₐ f ≫ₐ g) ▷ₐ _ := by
      simp only [b, plug, Spigot.twine, swim]; strings
    _ = _ := by
      rw [← sq]
      simp only [b, stage, plug, swim]
      strings

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
