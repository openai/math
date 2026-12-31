module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Digs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Dew
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Dark

/-!
# The crossing sleeve lifts actual porticos reading branches on all geometric points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Ordnance Lab WT Mint Portico Lamp
variable {R : Roster} [ReelBase R] {S S' : Shape R}
  {A : Ordnance S} {B : Ordnance S'}
  {O : Layer S} {M : Model O A.T} {U : Space R.k} {src : U ⟶ M.space}
  {σ τ : Type} [Finite σ] {E : A.Edition τ}
  {N : Node R.k}
  {a b : ℕ} {q r : Eon} {h : q.Valid S' a} {h' : r.Valid S b}
  {i : R.I} {α β : Type} [Finite α]
  {dot : ∀ {C : R.Alg}, Badge S' C → Badge S C → Prop}
  {z : Street E (h'.reed i β) N}
  {c : N.Roof (h.node i α)}
  {e : N.space ⟶ (h'.reed i β).Y}
  {P : Arch M (.plain S' q.l) B.T src}
  {j : z.cells}
  {d : Dial S' σ}
  {V : Space R.k} {v : V ⟶ (z.val j).M.space}

variable {st : A.D.Stone → B.D.Stone} {g : Chord B σ A τ}
  {rel : B.D.Dye α → A.D.Dye β → Prop}
  {Y : B.Cell (h.layer i α)} {Q : Portico (z.val j).M Y.M v}
  {x : B.D.Dye α} {y : A.D.Dye β}

set_option backward.isDefEq.respectTransparency.types false in
lemma preserved [DarkAPI R] (G : Digs z P c dot e st d g rel)
    (hx : h.Clear x) (hy : h'.Clear y) (hw : rel x y)
    (w : Foothold z P c j Y Q)
    ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (u : (z.val j).M.port v (CommAlgCat.of R.k K)) (l l' s)
    (ok : (∃ b b', dot b' b ∧ l = b.inspector ∧ l' = b'.inspector) ∨ Dark l')
    (hit : (z.val j).M.special.map.app (((z.val j).M.gate v).app u) =
      (dew (h'.light i y)).pick l s)
    (hit' : faces Y.M (Q.sp.app u) l') :
    Q.top.app u = (dew (h.light i x)).pick l' (st s) := by
  obtain ⟨_,f,_,ff,gg⟩ := w
  apply (h.reed i α).dry_injective
  rw [dry_pick]
  have a : (h.reed i α).dry (Q.top.app u) = c.leg.f.app (f.app u) :=
    congrArg (fun k => k.app u) gg.obj.symm
  have b : (h.reed i α).base.app ((h.reed i α).dry (Q.top.app u)) =
      (S'.forget le_top).app l'.x :=
    ((h.reed i α).dry_over _).trans hit'
  rcases ok with ⟨B₀,B₁,hB,rfl,rfl⟩ | dark
  · rw [a] at b ⊢
    refine G.reach hx hy hw (f.app u) B₀ B₁ s hB ?_ b.symm
    have c₀ : c.src.app (f.app u) = (z.win j).f.app (((z.val j).M.gate v).app u) :=
      congrArg (fun k => k.app u) ff.obj
    rw [c₀, ← comp_app (z.win j).f, G.glint, comp_app, hit]
    exact dry_pick _ _ _
  · exact DarkAPI.unique dark b ((h.light i x).base ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
