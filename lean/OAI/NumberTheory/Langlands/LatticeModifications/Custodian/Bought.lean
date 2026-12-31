module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Episode
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance

/-!
# Purchase at an unbatteried price sticker

Offer a move if bought at this sticker (the one-year receipt test,
with unit spectator).

This works even for the zero sticker to license arbitrary rotor
moves. Whenever the sticker pays a full price over an episode, such
purchases are authorized.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian
open Filter Mirror Epic
open scoped Ac
open Pillar (Orchard)

section
variable {g : Gear} {Y : g.N}

/-- Receipt test with unit spectator. -/
def Bought (L : Shelf g.c) (E : g.c.Cut Y) (v : Spigot Y) : Prop :=
  Tenant L (tUnit g.N) (g.c.wr E _) v

namespace Bought
variable {L : Shelf g.c} {E : g.c.Cut Y} {v : Spigot Y}

lemma rank (h : Bought L E v) : g.c.rank v.carrier = 1 :=
  Shop.Receipt.dives h |>.rank

lemma exists_buy (stock : Stock L) (sal : L.sal E) :
    ∃ v, Bought L E v :=
  Shop.issue stock.ready g.c.unit_rank (L.wr sal _)

lemma rotor (h : v.Rotor g.c.rank) : Bought L ⊤ v := by
  rw [Bought, g.c.wr_top]
  exact Shop.receipt_rotor _ h

end Bought
end


namespace Register

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {Y : Wire g} {σ : Type} {O : Orchard σ}
  {p : Register U g O.S Y} {v : Move Y} {L : Shelves g}
  {E : Plate g Y} {x : σ → ℝ} {b : O.Fee}

lemma Promising.authorized_bought (hp : p.Promising O L x)
    (r : p.crate.Room b)
    (full : p.Full b E)
    (bought : ∀ᶠ i in U.f, Bought (L i) (E i) (v i)) :
    p.Authorized O L x b v := by
  let F : Wire g := fun i => tUnit (g i).N
  refine ⟨F, E.wr F, bought, Crate.Full.cleared ?_⟩
  have eq : (p.pre E).wr F = (p.wr F).pre (E.wr F) :=
    funext (fun i => (g i).c.comap_wr _ _ _)
  rw [← eq]
  exact Crate.Full.wr (Eventually.of_forall fun i => (g i).c.unit_rank)
    full hp.fiscal.special.healthy r

end Register
end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
