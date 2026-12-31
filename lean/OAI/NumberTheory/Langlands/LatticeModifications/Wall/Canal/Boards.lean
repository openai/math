module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Meridian
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Helm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Tunnel

/-!
# Provenance of sail
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Ordnance Lamp Filter
variable {R : Roster} {S S' : Shape R}
  {A : Ordnance S} {B : Ordnance S'}
  {σ τ : Type} [Finite σ] [Finite τ]
  {b : (mate A B).ChartBook σ} {a : A.ChartBook τ}
  {g : Chord (mate A B) σ A τ}
  {L : Layer S} {M : Model L A.T} {n : ℕ} {U : Space R.k} {src : U ⟶ M.space}
  {Y : (mate A B).Rig} {X : A.Rig} {y : b.shelf.Active Y} {x : a.shelf.Active X}

structure Boards (c : Current S S') (dot : Bows S S')
    (P : Arch M (.plain S' n) B.T src)
    (k : Sail g y x) : Prop where
  paired : Paired c dot
  runs : Runs c P
  realize :
    ∃ (V : Space R.k) (v : V ⟶ X.M.space) (Q : Portico X.M Y.M v)
      (s : Portico.Shift X.M v M src),
      Helm P Q s dot X.r.scan Y.r.scan ∧ k.map.fee = Q.fee ∧ k.map.Tunnel Q.roof
  meridian : Meridian c k

/-- Via this lens we can realize the meridian on all sufficient rigs. -/
def Conveys (b : (mate A B).ChartBook σ) (a : A.ChartBook τ)
    (g : Chord (mate A B) σ A τ)
    (c : Current S S') (dot : Bows S S')
    (P : Arch M (.plain S' n) B.T src) (Y : (mate A B).Rig) : Prop :=
  ∀ᶠ X : A.Rig in atTop,
    ∀ (y : b.shelf.Active Y) (x : a.shelf.Active X),
    ∃ k : Sail g y x, Boards c dot P k

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
