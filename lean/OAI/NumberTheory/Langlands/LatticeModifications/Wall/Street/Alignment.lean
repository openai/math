module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Belt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Signal

/-!
# Alignment law
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

variable {D : Setting R} {r : Reading D O} {aim : D.Stone → R.JAll}

abbrev scan (M : Model O T) (u : EStamp M.gd) :=
  (pool M u).ι ≫ M.special.map

/-- The frequency-zero reduction of the medium has an actual gauge. -/
def Aligned (ρ : Radio c M u k) (r : Reading D O) (aim : D.Stone → R.JAll) : Prop :=
  ∃ g : (pool M u).space ⟶ Door R k, Echo c.i r aim (scan M u) g ∧
    ∀ {A : R.Alg} [PerfectRing A R.p] (x : (pool M u).space A),
      g.app x = ρ.send _ (pool_vanish x)

lemma charted_pool [ChartedAPI R.k] (hm : Charted M.special.space) :
    Charted (pool M u).space :=
  hm.red (u.pull M.gdSp).closed_supp.isLocallyClosed

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
