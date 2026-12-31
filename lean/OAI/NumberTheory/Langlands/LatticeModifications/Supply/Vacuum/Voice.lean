module

import OAI.NumberTheory.Langlands.StringDiagramTactic
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Speech
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Amplify

/-!
# Amplifying gate losses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac
variable {N : Ac.{0}} [Tensor N]


section
variable {c : Cost N} {X Y Z E H G J A : N}

def flip (X Y Z : N) : IsoA ((X ⊗ₒ Y) ⊗ₒ Z) ((X ⊗ₒ Z) ⊗ₒ Y) :=
  (tAssoc ..).trans ((((IsoA.refl _).tensor (tBraid ..))).trans (tAssoc ..).symm)

lemma loss_speaker (m : c.Meter) (r : c.rank H = 1)
    (f : Mor (X ⊗ₒ Y) Z) (s : IsoA (H ⊗ₒ G) J) (u : Mor E (A ⊗ₒ E))
    (p : Mor A (Y ⊗ₒ G)) :
    c.loss (Insert.one ((tInterchange ..).hom ≫ₐ f ⊗ₐ s.hom) (u ≫ₐ p ▷ₐ E)) =
      c.loss (Insert.one f (Insert.through p u)) := by
  -- (ZGE)H→(ZH)(GE)→((ZH)G)E→(ZJ)E
  let a : IsoA ((Z ⊗ₒ G ⊗ₒ E) ⊗ₒ H) ((Z ⊗ₒ J) ⊗ₒ E) :=
    (flip ..).trans ((tAssoc ..).symm.trans
      (((tAssoc ..).trans ((IsoA.refl _).tensor s)).tensor (IsoA.refl _)))
  refine loss_amplified m r (flip X E H).hom_isIso a.hom_isIso ?_
  dsimp only [a,flip,Insert.one,Insert.through,tInterchange,IsoA.trans,IsoA.symm,IsoA.refl,IsoA.tensor]
  strings

lemma one_post (f : Mor (X ⊗ₒ Y) Z) (p : Mor E (Y ⊗ₒ G)) (a : Mor Z H) :
    Insert.one f p ≫ₐ a ▷ₐ G = Insert.one (f ≫ₐ a) p := by
  simp [Insert.one,wr_seq]

end

variable {F X X' : Badges} {H J : Finset Badges} {d : Cell Badge}
  {c : Cost N} {w : Weave N Badge}

lemma Stock.loss_speak (h : Stock F c w) (k : Compatible F d H J)
    (r : Raised F d X X') (u : Spigot (w.v d)) :
    c.loss (speak w u H J X X' (Bits.top d.G)) = c.loss (w.gate X d u) := by
  rw [←r.cat.eq]
  exact loss_speaker h.workshop.toMeter (h.light H (k.cat.left.trans k.sub))
    (w.b.mul X d.A _) (h.valid.rotor.strong.mul_iso k.cat k.sub).iso u.val _

lemma address_zero {u : Spigot (w.v d)}
    (g : ∀ e : Pair d.G,
      speak w u H J X X' e.lo ≫ₐ w.emit X' (X' ∪ e.j) J e.j false ▷ₐ _ =
      speak w u H J X X' e.hi ≫ₐ w.emit X' (X' ∪ e.j) J e.j true ▷ₐ _) :
    address w u H J X X' ≫ₐ (fieldProblem w d J X').d ▷ₐ _ = 0 := by

  apply bipro.ext_in_wr; intro e
  rw [Mor.seq_assoc,Mor.zero_seq,←wr_seq,(fieldProblem w d J X').d_proj,
    wr_sub',Mor.seq_sub,sub_eq_zero,wr_seq,wr_seq,address]
  erw [←Mor.seq_assoc,bipro.liftWr_proj,←Mor.seq_assoc,bipro.liftWr_proj]
  exact g e

lemma coord_pair (h : Stock F c w) (r : d.Fits F) (e : Pair d.G) :
    w.coord d e.lo ≫ₐ w.emit d.A (d.A ∪ e.j) d.G e.j false =
    w.coord d e.hi ≫ₐ w.emit d.A (d.A ∪ e.j) d.G e.j true := by
  have k := congrArg (· ≫ₐ bipro.proj _ e) (h.valid.complex r)
  rw [Mor.seq_assoc,(w.cell d).d_proj,Mor.zero_seq,Mor.seq_sub,sub_eq_zero] at k
  erw [Weave.coord,Weave.coord,Mor.seq_assoc,Mor.seq_assoc]
  exact k


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
