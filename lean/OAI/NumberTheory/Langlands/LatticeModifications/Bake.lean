module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coal
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.Furnace
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Bazaar
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-! Trimming a column to a prescribed passive cut. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open ArithmeticShtukas

namespace Palet
variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable (G : Palet N C) {Y : N}

abbrev plume (a : Coal Y) := G.map a.p ⊤

def famine (H L : G.Cut Y) (a : Coal Y) :=
  gap (G.wr H a.F) (G.plume a ⊔ G.wr L a.F)

structure Baked (H : G.Cut Y) (a b : Coal Y) : Prop where
  good : b.Good G.rank
  lands : G.plume b ≤ G.wr H b.F
  pays (L : G.Cut Y) : L ≤ H → G.famine H L b = G.famine H L a
  below {X Z} (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z) :
    G.flame A f B b.ray ≤ G.flame A f B a.ray

private lemma gap_trim (s h l : G.Cut Y) (le : l ≤ h) :
    gap h ((s ⊓ h) ⊔ l) = gap h (s ⊔ l) := by
  rw [sup_comm _ l, ← sup_inf_assoc_of_le _ le, sup_comm l, inf_comm _ h,
    gap, gap, ← inf_assoc,inf_idem]

lemma gap_map_iso {X : N} {f : Mor X Y} (iso : f.IsIso) (u v : G.Cut X) :
    gap (G.map f u) (G.map f v) = gap u v := by
  rw [gap_eq,gap_eq,← G.map_sup]
  exact congrArg₂ _ (G.map_size_iso iso _) (G.map_size_iso iso _)

private lemma baked_wr (u v : G.Cut Y) (E : N) :
    gap (G.wr u E) (G.wr v E) = gap u v * G.rank E := by
  rw [gap_eq,gap_eq,← G.wr_sup,sub_mul]
  exact congrArg₂ _ (G.size_wr _ _) (G.size_wr _ _)

theorem cook (gate : G.RotorGate) (mono : G.ColumnMono)
    (H : G.Cut Y) (a : Coal Y) (ha : a.Good G.rank)
    {E P : N} (he : G.rank E = 1)
    (q : Mor P ((Y ⊗ₒ a.F) ⊗ₒ E))
    (fill : G.map q ⊤ = G.wr (G.plume a ⊓ G.wr H a.F) E)
    (z : Spigot P) (r : z.Rotor G.rank) :
    ∃ b, G.Baked H a b := by
  let q' := q ≫ₐ (tAssoc ..).hom
  have e : G.map q' ⊤ = G.swell (G.plume a ⊓ G.wr H a.F) E :=
    (G.map_seq ..).trans (congrArg _ fill)
  have eq := fun L : G.Cut Y => (G.assoc_wr_wr L a.F E).eq
  refine ⟨⟨_,P,q',z⟩,⟨?_,r⟩,?_,?_,?_⟩
  · exact (G.isRank.tensor _ _).trans (by rw [ha.rank,he,mul_one])
  · exact le_trans e.le ((G.map_mono _ (G.wr_mono inf_le_right)).trans (eq H).le)
  · intro L le
    change gap (G.wr H (a.F ⊗ₒ E)) (G.map q' ⊤ ⊔ G.wr L (a.F ⊗ₒ E)) = _
    rw [e,← eq,← eq L, swell, ← G.map_sup, G.gap_map_iso (tAssoc ..).hom_isIso,
      ← G.wr_sup,G.baked_wr,he,mul_one]
    exact G.gap_trim _ _ _ (G.wr_mono le)
  · intro X Z A f B
    exact G.through_compete A f B a.p (fun {_ _ _ _} => gate) (fun {_ _ _ _ _ _} => mono)
      ha.rotor (q := q') (le_trans e.le (G.map_mono _ (G.wr_mono inf_le_left))) he z r.rank

end Palet

namespace Armor

open CategoryTheory.Langlands

variable [ActionRealization.{0}] [RotorKit.{0,0}]
variable (A : Armor) (v : A.View)

theorem bake (supply : Spigot.Supply A.B.rank)
    {Y} (H : (A.socket v).palet.Cut Y) (sal : (A.socket v).full.shelf.sal H)
    (a : Coal Y) (ha : a.Good A.B.rank) :
    ∃ b, (A.socket v).palet.Baked H a b := by
  let S := (A.socket v).full.shelf
  have t := S.inf (S.map a.p (S.top _)) (S.wr sal a.F)
  obtain ⟨E,r,f,e⟩ := Lander.socket_covers (A.socket v) (A.rich v) A.spread _ t.2
  obtain ⟨z,h⟩ := supply ((Y ⊗ₒ a.F) ⊗ₒ E)
  exact (A.socket v).palet.cook (A.gate_open v) (A.charges v) H a ha r f e z h

end Armor

end OAI.NumberTheory.Langlands.LatticeModifications
