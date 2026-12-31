module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Rails
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Reflect
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.PorticoFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomePost

/-!
# The route of a crossing permit

`P` is the fixed arch for projections to the Low base.
`Q` is an actual portico to a Low cell; its `Reflects` says
that on bases this projection really is through P.
`Foothold` says also over the chosen palette roof.
`ByFoot` says the paid permit map comes from such a Q.
Thus on the branch one selects a ticket, and there is a real
passage through the recut, respecting the selection
(`Digs.reach` and `Digs.lift`).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Lab WT Mint Portico

variable {R : Roster} [ReelBase R] {S S' : Shape R}
  {A : Ordnance S} {B : Ordnance S'}
  {O : Layer S} {M : Model O A.T} {U : Space R.k} {src : U ⟶ M.space}
  {σ τ : Type} {E : A.Edition τ}
  {N : Node R.k}
  {a b : ℕ} {q r : Eon} {h : q.Valid S' a} {h' : r.Valid S b}
  {i : R.I} {α β : Type} [Finite α] [Finite β]

variable (z : Street E (h'.reed i β) N)
    (P : Arch M (.plain S' q.l) B.T src) (c : N.Roof (h.node i α))

section
variable (j : z.cells) (Y : B.Cell (h.layer i α))

def Foothold {V : Space R.k} {v : V ⟶ (z.val j).M.space}
    (Q : Portico (z.val j).M Y.M v) : Prop :=
  (∃ s, Q.Reflects P s) ∧ ∃ f, ∃ u : GD.Map ((z.val j).M.foyer v) c.domain.gd f,
    Together (u.trans c.forget.map) (Q.roof.forget.trans (z.win j).map) ∧
    Together (u.trans c.leg.map)
      (Q.topMap.trans (h.reed i α).openDry_equivariant.map)

def Foot : Prop :=
  ∃ (V : Space R.k) (v : V ⟶ (z.val j).M.space)
    (Q : Portico (z.val j).M Y.M v), Foothold z P c j Y Q
end

def ByFoot (d : Dial S' σ) (g : Chord B σ A τ)
    (Y : B.Cell (h.layer i α)) (j : z.cells)
    (m : ((homePost B d h i α).q Y).Map (z.post.q j)) : Prop :=
  ∃ (V : Space R.k) (v : V ⟶ (z.val j).M.space)
    (Q : Portico (z.val j).M Y.M v),
    Foothold z P c j Y Q ∧ m = ⟨g.width,Q.fee⟩

variable (dot : ∀ {C : R.Alg}, Badge S' C → Badge S C → Prop)

def Reach {D D' : Setting R} (e : N.space ⟶ (h'.reed i β).Y)
    (st : D.Stone → D'.Stone) (x : D'.Dye α) (y : D.Dye β) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (p : c.U (CommAlgCat.of R.k K)) (b b' d), dot b' b →
    e.app (c.src.app p) = (h'.light i y).pick b.inspector d →
    b'.low q.l = (h.reed i α).base.app (c.leg.f.app p) →
    c.leg.f.app p = (h.light i x).pick b'.inspector (st d)

def LiftBadges (e : N.space ⟶ (h'.reed i β).Y) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (p : c.U (CommAlgCat.of R.k K)) (b : Badge S _),
    b.low _ = (h'.reed i β).base.app (e.app (c.src.app p)) →
    ∃ b', dot b' b ∧ b'.low _ = (h.reed i α).base.app (c.leg.f.app p)

def LiftDoors {O' : Layer S'} {T : Trait S} {T' : Trait S'}
    {M : Model O T} {v : U ⟶ M.space}
    (P : Arch M O' T' v) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (t : M.port v (CommAlgCat.of R.k K)) (b : Badge S _),
    b.low _ = M.special.base.app ((M.gate v).app t) →
    ∃ b', dot b' b ∧ b'.low _ = P.recipient.special.base.app (P.sp.app t)

structure Digs [Finite σ]
    (e : N.space ⟶ (h'.reed i β).Y)
    (st : A.D.Stone → B.D.Stone)
    (d : Dial S' σ) (g : Chord B σ A τ)
    (rel : B.D.Dye α → A.D.Dye β → Prop) : Prop where
  glint (j) : (z.win j).f ≫ e =
    (z.val j).M.special.map ≫ (h'.reed i β).openDry
  lift : LiftBadges c dot e
  reach ⦃x y⦄ : h.Clear x → h'.Clear y → rel x y → Reach c dot e st x y
  rails : Rails (homePost B d h i α) z.post g rel c (ByFoot z P c d g)
end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
