module

public import OAI.NumberTheory.Langlands.LatticeModifications.GearBottle
public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps

/-! ## Equivariant stamp from the universal bottle section -/

@[expose] public noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

/-- Stamp of an invariant section, equivariantly. -/
def ELine.secStamp (L : ELine G) (s : L.sheaf.val.Sec)
    (h : ∀ {A} {x y : X A} {a} (e : G.Edge a x y), L.sheaf.act e (s.eval x) = s.eval y) :
    EStamp G where
  L := L.dual
  e := ⟨(QIdeal.Stamp.ofSec L.val s).e, by
    intro A x y a e v
    rw [QIdeal.Stamp.app_ofSec, ←h e]
    exact EQC.happ_act L.bund (EQC.unit G) e v (s.eval x)⟩

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.uGear
open AG uAtlas

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (σ : E ≃ E)
  {A B : List (Step n E)} {x y : Step n E} {l m : ℕ∞}
  (h : Room (A ++ ([x,y] ++ B)) l m)
  (h' : Room (A ++ ([y,x] ++ B)) l m)
  (hl : 0 < l)

abbrev sepiaInk (hy : y.rank = 1) : ELine (bottleGD p k σ h h') :=
  ⟨bottle p k σ h h' hl y.down, (pair.bottle_rank p k x y _ hy).pull (core ..)⟩

def sepia (hy : y.rank = 1) : EStamp (bottleGD p k σ h h') :=
  (sepiaInk p k σ h h' hl hy).secStamp (blot h h' hl y.down)
    (fun e => act_blot h h' hl e y.down)

end OAI.NumberTheory.Langlands.LatticeModifications.uGear
