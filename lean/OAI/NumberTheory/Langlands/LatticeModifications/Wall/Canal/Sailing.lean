module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye.Tin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.ScaleCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.QuayGood
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.FootTrace
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Flag

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Canal
open _root_.CategoryTheory AG Space Ordnance Lamp WT Mint Filter Portico

variable {R : Roster} {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}
    {σ τ : Type} [Finite σ] [Finite τ]
    {g : Chord (mate A B) σ A τ} {o : Current S S'}


lemma Passage.freight_good [ChartedAPI R.k]
    {b : (mate A B).ChartBook σ} {a : A.ChartBook τ}
    (p : Passage b a g o) :
    (freight b a g o).Good where
  launch := p.casts _
  unique := p.unique
  pre := by
    intro X X' Y _ _ _ i j h jh
    obtain ⟨k,e⟩ := Freight.local_arr h
    exact Traces.low jh X'.nice.toValid (e ▸ slip k)
  post := by
    intro X Y Y' _ _ _ i j h jh
    obtain ⟨k,e⟩ := Freight.local_arr jh
    exact Traces.high h Y.nice.toValid (e ▸ slip k)

variable [ReelBase R] [DarkAPI R] [VNearAPI R.k] [ChartedAPI R.k]
  {O : Layer S} {M : Model O A.T} {U : Space R.k} {src : U ⟶ M.space}
  {E : A.Edition τ} {N : Node R.k}
  {a b : ℕ} {q r : Eon} {h : q.Valid S' a} {h' : r.Valid S b}
  {i : R.I}
  {dot : ∀ {C : R.Alg}, Badge S' C → Badge S C → Prop}
  {z : Street E (h'.reed i Unit) N}
  {c : N.Roof (h.node i Unit)}
  {e : N.space ⟶ (h'.reed i Unit).Y}
  {P : Arch M (.plain S' q.l) (mate A B).T src}
  {d : Dial S' σ} {s : ℤ}

variable
    (p : Passage ((mate A B).alcove d) E.chart g o)
    (G : Digs z P c dot e id d g (fun x y => y.Reads 1 s some x (R.keystone q.t)))
    (run : Runs o P) (pair : Paired o dot) (n : Narrow o B.T)
include p G run pair n

lemma flagged {j k} {l : Post.Pass B (homePost (mate A B) d h i Unit) z.post g s c j k}
    (t : ByFoot z P c d g j k l.map) :
    l.Flagged (freight ((mate A B).alcove d) E.chart g o) := by
  rintro x y hx hy w L H v w' s mer _ _ ⟨_,low,rfl⟩ ⟨_,high,rfl⟩
  have tr := byFoot_trace G hx.clear hy.clear w run pair n t
  change Meridian o s at mer
  exact p.same j.nice.toValid
    (tr.high (z.val k).nice.toValid (turns high))
    (Traces.low mer L.nice.toValid (turns low))

lemma on_deck (j : (homePost (mate A B) d h i Unit).cells) :
    ∀ᶠ k in z.post.soon,
      ∃ l : Post.Pass B (homePost (mate A B) d h i Unit) z.post g s c j k,
        l.Flagged (freight ((mate A B).alcove d) E.chart g o) :=
  (pass_by G.rails j).mono fun _ ⟨l,t⟩ => ⟨l,flagged p G run pair n t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
