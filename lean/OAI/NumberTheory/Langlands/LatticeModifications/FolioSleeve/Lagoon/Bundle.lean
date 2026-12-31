module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Paper
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Keeps
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Written
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Slots
public import OAI.NumberTheory.Langlands.LatticeModifications.WriteFlat

/-!
# Bundle of old and new
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

namespace Lagoon
open Supply Vacuum Finset Filter Dust
open scoped Topology


variable {N : Ac.{0}} [Tensor N]

def ice (S : Scheme) (T : Tray) (A : Badges) := A ⊆ T.badges ∧ ¬ S.Color A

structure BundleWeave (S : Scheme) (T : Tray) (c : Cost N)
    (w w₀ : Weave N Badge) : Prop where
  keeps : Keeps (ice S T) w w₀
  stock : Stock T.badges c w
  flat : w.Flat T.badges
  stock₀ : Stock T.badges c w₀
  flat₀ : w₀.Flat T.badges

namespace BundleWeave

variable {S : Scheme} {d : Draft} {T : Tray} {c : Cost N}
    {w w₀ : Weave N Badge} {A B C : Tokens}
    (g : BundleWeave S T c w w₀) (p : S.Legible d T)

lemma cell (h : A.Plain) : T.cell A = ⟨A.pay,∅⟩ := by
  rw [Tray.cell,h.base,h.dust]

include g p

lemma studio : Studio (S.book d w) c T.kit.tokens :=
  ⟨p.valid g.stock.valid,g.stock.workshop.toMeter,p.slotSplit g.stock.signed_sep⟩

lemma paper : Paper T (S.book d w) (T.weaveBook w₀) where
  obj m h := by
    rw [p.page_plain g.flat m h,g.keeps.book]
    change _ = w₀.v (T.cell _)
    rw [cell h]
    exact (g.flat₀ _ (h.badges p.names m) (Bits.top ∅)).src.symm
  mul j m h := by
    refine (p.mul_plain g.stock.valid g.flat j m h).trans ?_
    rw [g.keeps.book]
    change ArrowEq _ (w₀.mult _ _ _)
    rw [cell h,cell (h.mono j.left),cell (h.mono j.right)]
    exact (WriteFlat.mult g.stock₀.valid g.flat₀ j.pay (h.badges p.names m)).symm

omit p
lemma congr {T' : Tray} (e : T.badges = T'.badges) :
    BundleWeave S T' c w w₀ := by
  have z : ice S T = ice S T' := by unfold ice; rw [e]
  exact ⟨z ▸ g.keeps,e ▸ g.stock,e ▸ g.flat,e ▸ g.stock₀,e ▸ g.flat₀⟩

end BundleWeave

end Lagoon
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
