module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.TwineBeats
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Composition estimates along cubical steps

Two steps acting on wires X→Y→Z with disjoint carriers. Estimates:
* zero (or small) fees compose;
* zero (or small) detection errors compose;
* monic on matching strips composes.

Pointwise in a palet, for use also in estimates in individual epochs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] {X Y Z : N}
variable (G : Palet N C)

def nick (A B : G.Cut X) :=
  G.size (A ⊔ B) - G.size B

def fog (A : G.Cut X) (f : Mor X Y) (B : G.Cut Y) :=
  G.nick (G.comap f B) A

variable (A : G.Cut X)

lemma nick_inf (B : G.Cut X) :
    G.nick A B = G.size A - G.size (A ⊓ B) := by
  unfold nick; linarith [G.modular A B]

lemma nick_top : G.nick A ⊤ = 0 := by simp [nick]

lemma nick_nonneg (B : G.Cut X) : 0 ≤ G.nick A B :=
  sub_nonneg.mpr (G.size_mono le_sup_right)

lemma nick_anti {B D : G.Cut X} (h : B ≤ D) : G.nick A D ≤ G.nick A B := by
  rw [nick_inf,nick_inf]; exact sub_le_sub_left (G.size_mono (inf_le_inf le_rfl h)) _

lemma nick_mono (D : G.Cut X) {B : G.Cut X} (h : A ≤ B) : G.nick A D ≤ G.nick B D := by
  exact sub_le_sub_right (G.size_mono (sup_le_sup h le_rfl)) _

lemma nick_sup (B D : G.Cut X) :
    G.nick (A ⊔ B) D = G.nick A (B ⊔ D) + G.nick B D := by
  unfold nick; rw [sup_assoc]; abel

lemma nick_sup_le (B D : G.Cut X) :
    G.nick (A ⊔ B) D ≤ G.nick A D + G.nick B D := by
  rw [nick_sup]; exact add_le_add (G.nick_anti _ le_sup_right) le_rfl

lemma nick_triangle (B D : G.Cut X) :
    G.nick A D ≤ G.nick A B + G.nick B D := by
  apply le_trans (G.nick_mono _ _ (le_sup_left (b := B)))
  rw [nick_sup]; exact add_le_add (G.nick_anti _ le_sup_left) le_rfl

lemma nick_wr (B : G.Cut X) (E : N) :
    G.nick (G.wr A E) (G.wr B E) = G.nick A B * G.rank E := by
  unfold nick; rw [← wr_sup, size_wr, size_wr, sub_mul]

lemma nick_hop (L H D : G.Cut X) :
    G.nick A L + G.nick H D - G.nick H L - G.nick A H - G.nick L D ≤ G.nick A D := by
  have h := G.nick_sup H A L
  rw [sup_comm H, G.nick_sup] at h
  linarith [G.nick_anti A (le_sup_left (a := H) (b := L)), G.nick_triangle H (A ⊔ L) D,
    G.nick_sup_le A L D]

section

variable (f : Mor X Y) (g : Mor Y Z) (B : G.Cut Y) (D : G.Cut Z)

lemma cost_nick : G.cost A f B = G.nick A (G.comap f B) := by
  rw [nick_inf, cost_comap]

lemma cost_hop_le :
    G.cost A (f ≫ₐ g) D ≤ G.cost A f B + G.cost B g D := by
  rw [cost_seq, cost_nick, cost_nick _ B]
  exact G.nick_triangle ..

lemma cost_hop (H : G.Cut Y) :
    G.cost A f B + G.cost H g D - G.nick H B - G.cost A f H - G.cost B g D
      ≤ G.cost A (f ≫ₐ g) D := by
  rw [cost_seq, cost_nick _ _ g, cost_nick _ B, cost_nick _ (G.map f A)]
  exact G.nick_hop ..

lemma nick_comap (E : G.Cut Y) : G.nick (G.comap f B) (G.comap f E) ≤ G.nick B E := by
  rw [← cost_nick]
  exact G.nick_mono _ _ ((G.map_le f).mpr le_rfl)

lemma fog_hop_le :
    G.fog A (f ≫ₐ g) D ≤ G.fog B g D + G.fog A f B := by
  have s : G.comap (f ≫ₐ g) D = G.comap f (G.comap g D) := by
    simp only [comap, AF.map_seq, Mor.seq_pull]
  unfold fog; rw [s]
  exact (G.nick_triangle _ (G.comap f B) _).trans (add_le_add (G.nick_comap ..) le_rfl)

lemma fog_price :
    G.fog A f B = G.cost A f B + G.nick ⊤ A - G.cost ⊤ f B := by
  rw [fog, cost_nick, cost_nick]
  unfold nick
  rw [sup_comm _ A, top_sup_eq, top_sup_eq]
  abel

end

variable {P Q R : N}

def tear (x : Spigot P) (U : G.Cut X) (f : Mor (X ⊗ₒ P) Y) (B : G.Cut Y) :=
  G.fog (G.wr U _) (plug x.val f) (G.wr B _)

lemma tear_price (x : Spigot P) (f : Mor (X ⊗ₒ P) Y) (B : G.Cut Y) :
    G.tear x A f B =
      G.fee x A f B + G.nick ⊤ A * G.rank x.carrier - G.fee x ⊤ f B := by
  rw [tear, fog_price, ← nick_wr, fee, fee, G.wr_top]

variable (x : Spigot P) (y : Spigot Q) (B : G.Cut Y)
  (f : Mor (X ⊗ₒ P) Y) (g : Mor (Y ⊗ₒ Q) Z)

lemma fog_stage (E : N) (i : IsoA E (x.carrier ⊗ₒ y.carrier)) :
    G.fog (G.wr A _) (stage x y E i f) (G.wr B _) =
      G.tear x A f B * G.rank y.carrier := by
  rw [tear_price, fog_price, cost_stage, ← G.wr_top, cost_stage, nick_wr, G.isRank.iso i,
    G.isRank.tensor, sub_mul, add_mul, mul_assoc]

variable (p : Mor (P ⊗ₒ Q) R) (k : Mor (X ⊗ₒ R) Z) (D : G.Cut Z)
  (sq : f ▷ₐ Q ≫ₐ g = (tAssoc ..).hom ≫ₐ X ◁ₐ p ≫ₐ k)
  (hx : G.rank x.carrier = 1) (hy : G.rank y.carrier = 1)

include sq hx hy

lemma fee_twine_le :
    G.fee (Spigot.twine p x y) A k D ≤ G.fee x A f B + G.fee y B g D := by
  rw [fee, plug_twine _ _ _ _ _ _ sq]
  dsimp only [Spigot.twine]
  apply (G.cost_hop_le _ _ _ (G.wr B _) _).trans
  rw [G.cost_stage, G.cost_stage, hx, hy, mul_one, mul_one]

lemma tear_twine_le :
    G.tear (Spigot.twine p x y) A k D ≤ G.tear y B g D + G.tear x A f B := by
  rw [tear, plug_twine _ _ _ _ _ _ sq]
  dsimp only [Spigot.twine]
  apply (G.fog_hop_le _ _ _ (G.wr B _) _).trans
  rw [G.fog_stage, G.fog_stage, hx, hy, mul_one, mul_one]

lemma fee_twine_hop (H : G.Cut Y) :
    G.fee x A f B + G.fee y H g D - G.nick H B - G.fee x A f H - G.fee y B g D ≤
      G.fee (Spigot.twine p x y) A k D := by
  conv => rhs; rw [fee]
  rw [plug_twine _ _ _ _ _ _ sq]
  dsimp only [Spigot.twine]
  apply le_trans _ (G.cost_hop _ _ _ (G.wr B _) _ (G.wr H _))
  rw [G.cost_stage, G.cost_stage, G.cost_stage, G.cost_stage, G.nick_wr, G.isRank.tensor, hx, hy,
    mul_one, mul_one, mul_one, mul_one, mul_one, mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
