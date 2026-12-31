module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Helm.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Fire

/-!
# Producing a canal passage from screen-level hoists.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Lamp Portico Filter
variable {R : Roster} {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}
  {σ τ : Type} [Finite σ] [Finite τ]
  {n k : ℕ} {M : Model (.plain S k) A.T}
  {U : Space R.k} {src : U ⟶ M.space}

structure Locks
    (E : A.Edition τ) (d : Dial S' σ) (g : Chord (mate A B) σ A τ)
    (c : Current S S') (dot : Bows S S') (P : Arch M (.plain S' n) B.T src) : Prop where
  pol : M.Polarized
  loose : M.Loose A.N
  pin : E.Pinches d g.width P
  hear : P.Hears id dot g.call
  hold : P.Holds A.N B.N
  run : Runs c P

namespace Locks
variable [SmithAPI R] [VNearAPI R.k] [ChartedAPI R.k] [PlateauAPI R]
  [Counter.TunnelAPI R.toGround]
  {E : A.Edition τ} {d : Dial S' σ} {g : Chord (mate A B) σ A τ}
  {c : Current S S'} {dot : Bows S S'} {P : Arch M (.plain S' n) B.T src}
  (l : Locks E d g c dot P)
  (a : A.Body) (b : (mate A B).Body) (w : Paired c dot) (thin : Narrow c B.T)
  (Y : (mate A B).Rig)
include l a b w thin

lemma of_hoist (Z : A.Rig) {V : Space R.k} {v : V ⟶ Z.M.space}
    {s : Shift Z.M v M src}
    (u : Hoist (channel P s) dot Z.r.scan Y.r.scan) :
    Conveys ((mate A B).alcove d) E.chart g c dot P Y := by
  have hold := ebb_holds l.hold (ENat.natCast_le_natCast.mp u.le)
  obtain ⟨Z',m,e,fire⟩ := u.glaze.castCell (B := mate A B) (X := Z.cell)
    (hold.pre s l.pol.toValid Z.nice.toValid Z.loose) Y.cell
  filter_upwards [eventually_ge_atTop (Z'.rig Z.r)] with X h
  obtain ⟨t⟩ := h
  have reads : (m.trans t.cell).layer.Reads X.r Z.r := by
    rw [Cell.Arrow.layer_trans,e]
    exact t.reads.trans (.refl _)
  obtain ⟨Q,f⟩ := fire t.cell
    (shiftPB v s.cover _ (m.trans t.cell).unit (m.trans t.cell).equivariant) rfl
  refine (u.helm (p' := X.r.scan) ?_ f).pass a b l.run w thin l.pin l.hear
  exact reads

lemma of_screen [ClearSky R] [Clamber S]
    (O : Layer S) (p : Reading A.D O) (ho : A.Holds O) (big : k ≤ O.level)
    (build :
      ∀ (X : A.Cell O) {V : Space R.k} {v : V ⟶ X.M.space} (s : Shift X.M v M src),
      Flush (channel P s) dot p.scan → Nonempty (Hoist (channel P s) dot p.scan Y.r.scan)) :
    Conveys ((mate A B).alcove d) E.chart g c dot P Y := by
  obtain ⟨X,m,f,eqv⟩ := a.rise (O.forgetPlain big) M rfl ho l.pol l.loose
  let s := shiftPB src P.cover m (by rw [f]; rfl) eqv
  have flush : Flush (channel P s) dot p.scan := by
    intro _ _ _ _ _ x
    obtain ⟨i,g,e⟩ := legible p ((channel P s).hi.app x)
    obtain ⟨j,t,u⟩ := (l.run.pre s).special x i
      ((congrArg O.spBase.app e.symm).trans (p.base i g))
    rw [pre_sp] at u
    exact ⟨i,j,g,(w t).imp_right And.right,e.symm,u⟩
  obtain ⟨u⟩ := build X s flush
  exact of_hoist l a b w thin Y (X.rig p) u

end Locks

section
variable {E : A.Edition τ} {d : Dial S' σ} {g : Chord (mate A B) σ A τ}
  {c : Current S S'} {dot : Bows S S'} {P : Arch M (.plain S' n) B.T src}

omit [Finite τ] in
lemma Locks.flows [ScreenAPI R] [ChartedAPI R.k]
    (l : Locks E d g c dot P) (x : A.D.Stone) :
    Flows c := by
  obtain ⟨X,v⟩ := ScreenAPI.any A.D S
  obtain ⟨Y,_,_,e⟩ := ScreenAPI.raise v (le_max_right k _)
  have le : k ≤ Y.level := by rw [e]; exact le_max_left ..
  intro _ r
  exact l.run.flows l.pol.toValid
    ((Y.forgetPlain le).reed.push Y.reading.scan) x r

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
