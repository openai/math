module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.FootTrace

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp Canal _root_.Filter
variable [WK.StackAPI R.k] {σ τ : Type}

private lemma offload {P : Counter T σ} {N N' Z : Node R.k} (w : Window N P)
    (v : Z.Map N') {f} (a : GD.Map Z.gd w.view.gd f)
    (c : N'.Roof N) {g} (u : GD.Map Z.gd c.domain.gd g)
    (l : Together (u.trans c.forget.map) v.map)
    (r : Together (u.trans c.leg.map) (a.trans w.map))
    (x : N.K) :
    Carries a (w.gaze.kPull x) (v.kPull (c.kPull x)) := by
  let m : Z.Map c.domain :=
    ⟨g,u,fun p h => by
      change ptMap c.forget.f (ptMap g p) ∈ N'.cap at h
      rw [← ptMap_comp,l.obj] at h
      exact v.sub h⟩
  let b : Z.Map w.view :=
    ⟨f,a,fun p h => by
      change ptMap w.f (ptMap f p) ∈ N.cap at h
      rw [← ptMap_comp,← r.obj] at h
      exact (m.trans c.leg).sub h⟩
  have o : c.Over v (b.trans w.gaze) := ⟨m,l.transform,r.transform⟩
  exact ⟨b.sub,(b.kPull_trans _ _).symm.trans (o.kPull x).symm⟩


open Lab
variable [Finite σ] [Finite τ] {A : Ordnance S} {B : Ordnance T}
  {L : Layer S} {M : Model L A.T} {U : Space R.k} {src : U ⟶ M.space}
  {d : Dial T σ} {E : A.Edition τ} {g : Chord (mate A B) σ A τ}
  {N : Node R.k} {i : R.I} {a b : ℕ} {q r : Eon} {j : ℕ}

lemma tug [ReelBase R] [DarkAPI R] [VNearAPI R.k] [ChartedAPI R.k]
    {h : q.Valid T a} {h' : r.Valid S b}
    {dot : Bows S T} {P : Arch M (.plain T q.l) B.T src}
    {z : Street E (h'.reed i Unit) N} {c : N.Roof (h.node i Unit)}
    {e : N.space ⟶ (h'.reed i Unit).Y}
    {rel : A.D.Dye Unit → A.D.Dye Unit → Prop}
    (D : Digs (B := mate A B) z P c dot e id d g rel)
    (ok : ∀ Y, E.ok (z.val Y)) (healthy : ∀ Y, (E.q (z.val Y)).Healthy)
    {x y} (hx : h.Clear x) (hy : h'.Clear y) (hw : rel x y)
    {o} (run : Runs o P) (paired : Paired o dot) (n : Narrow o B.T)
    {X : (mate A B).Cell (h.layer i Unit)}
    (s : Slice ((homeStreet (mate A B) d h i Unit).win X) j) :
    ∀ᶠ Y in z.soon, ∃ t : Slice (z.win Y) j,
      t.k = c.kPull s.k ∧
      ∃ V, ∃ v : V ⟶ (z.val Y).M.space, ∃ Q : Portico _ X.M v,
        Ferry P dot o (dew (h.light i x)) (dew (h'.light i y)) g.width Q s.tray t.tray := by
  filter_upwards [D.rails.goes X]
  rintro Y ⟨m,w⟩
  have tr := byFoot_trace D hx hy hw run paired n w
  obtain ⟨-,good,-,sq,-⟩ := D.rails.earns w
  obtain ⟨V,v,Q,u,rfl⟩ := w
  refine ⟨⟨_,_,s.pay.carry sq good (healthy Y)⟩, rfl,
    V,v,Q,ok Y,rfl,u.1,fun _ _ _ _ _ a => preserved D hx hy hw u a,tr,
    ?_, good,healthy Y,rfl⟩
  let g := (z.win Y).view.fromRestrict ((z.val Y).M.gate v)
  change Carries _ _ (g.kPull ((z.win Y).gaze.kPull (c.kPull s.k)))
  rw [← Node.Map.kPull_trans]
  obtain ⟨-,_,b,l,r⟩ := u
  exact offload _ _ _ c b l r s.k

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
