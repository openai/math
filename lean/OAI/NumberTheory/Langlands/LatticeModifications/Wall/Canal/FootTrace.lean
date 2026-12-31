module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Foot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Pre
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Raw

/-!
# Crossing traces.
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
  {P : Arch M (.plain S' q.l) (mate A B).T src}
  {j : z.cells}
  {d : Dial S' σ}
  {V : Space R.k} {v : V ⟶ (z.val j).M.space}

variable [DarkAPI R] {o : Current S S'}
  {g : Chord (mate A B) σ A τ}
  {rel : A.D.Dye α → A.D.Dye β → Prop}
  {Y : (mate A B).Cell (h.layer i α)}
  {x : A.D.Dye α} {y : A.D.Dye β}
  (G : Digs z P c dot e id d g rel)
  (hx : h.Clear x) (hy : h'.Clear y) (hw : rel x y)
  (run : Runs o P) (p : Paired o dot)
include G hx hy hw run p

lemma foothold_reads {Q : Portico (z.val j).M Y.M v}
    (w : Foothold z P c j Y Q) :
    Reads o Q (dew (h'.light i y)) (dew (h.light i x)) where
  runs := by
    obtain ⟨s,t⟩ := w.1
    exact Runs.forget (run.pre s) t.tgt
  picks := by
    intro _ _ _ _ _ u l l' s f
    exact preserved G hx hy hw w u l l' s ((p f).imp_right And.right)

lemma byFoot_trace [VNearAPI R.k] [ChartedAPI R.k] (n : Narrow o B.T)
    {m} (w : ByFoot z P c d g Y j m) :
    Traces (z.val j).M Y.M (dew (h'.light i y)) (dew (h.light i x)) o.link m.fee := by
  obtain ⟨_,_,_,w,rfl⟩ := w
  exact (foothold_reads G hx hy hw run p w).trace n Y.nice.toValid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
