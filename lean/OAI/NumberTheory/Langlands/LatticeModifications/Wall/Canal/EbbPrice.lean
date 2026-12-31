module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Bend
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition.Pinches.Pinch

/-!
# Pinching descends to lower arch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Portico
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space}

lemma actor_tie {A : Space R.k} {G : GD A} {B : Space R.k}
    {q : B ⟶ S.inputs} {l} {F : Reframe l q}
    {f g : A ⟶ B} (u : GD.Map G F.gd f) (w : GD.Map G F.gd g) (e : f = g)
    (a : ∀ {C} (z : G.arr C), (u.arr.app z).actor = (w.arr.app z).actor) :
    u.arr = w.arr := by
  ext C z
  apply Reframe.Arrow.ext _ (a z)
  cases e
  exact (u.src _).trans (w.src _).symm

lemma tie_pic {A B : Space R.k} {G : GD A} {H : GD B}
    {f g : A ⟶ B} (u : GD.Map G H f) (w : GD.Map G H g)
    (e : f = g) (a : u.arr = w.arr) (d) :
    EPicR.pull u d = EPicR.pull w d := by
  cases e; cases u; cases w; cases a; rfl

lemma bend_price (P : Portico M N src)
    {L : Layer S'} {Z : Model L T'} (f : N.Map Z)
    (e : f.layer.e = 1) (eqv : N.act.Equivariant Z.act f.map)
    (h : (1 : ℕ∞) ≤ L.level) {σ : Type} (d : Dial S' σ) (w) :
    EPicR.pull (bend P f e eqv).spMap (d.price _ w) =
      EPicR.pull P.spMap (d.price _ w) := by
  change _ = EPicR.pull _ (N.special.hrz _)
  rw [← f.special.pull_hrz h, ← EPicR.pull_comp]
  apply tie_pic _ _ (bend_sp ..)
  apply actor_tie _ _ (bend_sp ..)
  exact bend_actor_sp P f e eqv

lemma ebb_pinches
    {σ τ : Type} [Finite σ]
    {A : Ordnance S} {E : A.Edition τ}
    {M : Model O A.T} {src : U ⟶ M.space}
    {P : Arch M O' T' src}
    {d : Dial S' σ} {g}
    (pin : E.Pinches d g P)
    {n : ℕ} (pos : (1 : ℕ∞) ≤ n) (l : n ≤ O'.level) :
    E.Pinches d g (ebb n P l) where
  nonneg := pin.nonneg
  lit := pin.lit
  eq w := by
    erw [ebb,bend_price _ _ _ _ pos]
    exact pin.eq w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
