module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.ClipGarden
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanBox

/-! # Full-seed solvency -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG _root_.CategoryTheory

variable {I : Type} {M : Machine I} {D : Type} [AddCommGroup D]
  {eff : D → Prop} {C : Type} [Category.{0} C] [Preadditive C]

namespace Grove

/-- Solvency at full-seed level, by testing each row. -/
structure Greenery (g : Grove M) (X : (g.seeds eff).Rep C)
    (peel : Prop) (G : Guard M) : Prop where
  basic : g.hedge.Basic
  soil : g.hedge.Soil
  quiet : X.Quiet
  plants (d) : g.Plants (X.row d)
  turnip : ∃ T, (∀ d, g.Cooperates (X.row d) T) ∧ T.Strong g.hedge G peel

abbrev Green (g : Grove M) (X : (g.seeds eff).Rep C) :=
  g.Greenery X False g.hedge.guard

variable {g : Grove M} {X : (g.seeds eff).Rep C}

theorem Plants.curry (q : X.Quiet) (h : ∀ d, g.Plants (X.row d)) :
    g.Plants (X.curry q) where
  same u v m := by ext d; exact (h d).same u v m
  id u m := by ext d; exact (h d).id u m
  seq u v w m := by ext d; exact (h d).seq u v w m
  sums u v m := by
    ext d
    change _ = (Graph.Rep.atObj d).map (∑ k, (X.curry q).map (u k))
    rw [Functor.map_sum]
    exact (h d).sums u v m

omit [Preadditive C] in
theorem Cooperates.curry (q : X.Quiet) {T}
    (h : ∀ d, g.Cooperates (X.row d) T) : g.Cooperates (X.curry q) T where
  unit f m := Graph.Rep.isIso _ (fun d => (h d).unit f m)
  agrees u v m := by ext d; exact (h d).agrees u v m

variable {H : Hedge M} {X : (H.grove.seeds eff).Rep C}

theorem Green.solvent (w : H.grove.Green X) : H.Solvent (X.curry w.quiet) where
  toBasic := w.basic
  toSoil := w.soil
  plants := Plants.curry _ w.plants
  turnip :=
    let ⟨_,h,k⟩ := w.turnip
    ⟨_,Cooperates.curry _ h,k⟩

theorem Greenery.strips {G} (w : H.grove.Greenery X True G)
    (h : G.Healthy H.st.U) (k : G.Narrower H.guard H.st.U) :
    H.Strips (X.curry w.quiet) G where
  toBasic := w.basic
  toSoil := w.soil
  plants := Plants.curry _ w.plants
  healthy := h
  narrow := k
  turnip :=
    let ⟨_,h,k⟩ := w.turnip
    ⟨_,Cooperates.curry _ h,k⟩

end Grove

namespace Hedge

/-- Resolve and reach for a horizontal subgraph extended along vertical edges. -/
structure Refuge (H : Hedge M) (X : (H.grove.seeds eff).Rep C)
    {A : Graph} (u : A.Map H.grove.graph) : Prop where
  resolves : X.Resolves (u.box (.id _))
  reach (a : H.Plot) :
    ∃ (i : A.Obj) (b : H.Plot)
      (e : H.grove.edge a b) (f : H.grove.edge (u.obj i) b),
      a.val.aux = b.val.aux ∧ a.val.width = b.val.width ∧
      (u.obj i).val.aux = b.val.aux ∧ (u.obj i).val.width = b.val.width ∧
      (∀ d, IsIso ((X.row d).map e)) ∧ (∀ d, IsIso ((X.row d).map f))

variable {H : Hedge M}

theorem Shelters.refuge {X : (H.grove.seeds eff).Rep C}
    {A : Graph} {u : A.Map H.grove.graph} {q : X.Quiet}
    (h : H.Shelters (X.curry q) u) : H.Refuge X u where
  resolves := Graph.Rep.resolves_box q h.resolves
  reach a := by
    obtain ⟨_,_,e,f,p,t,r,s,v,w⟩ := h.reach a
    exact ⟨_,_,e,f,p,t,r,s,
      fun d => inferInstanceAs (IsIso (((X.curry q).map e).app d)),
      fun d => inferInstanceAs (IsIso (((X.curry q).map f).app d))⟩

theorem Includes.refuge {R : M.Revision} {K : Hedge (M.revise R)}
    {X : (K.grove.seeds eff).Rep C} (j : H.Includes K) (r : H.Retains K)
    (role : Supply.HasRole H.st.U H.roles) (w : K.grove.Green X) :
    K.Refuge X j.graph :=
  (j.shelters r role w.solvent).refuge

end Hedge

namespace Clippings.Valid

variable {J : Type} {S : J → Type} {p : ∀ j, S j → I} {U : UFrame J}
  {c : Clippings U M p} {X : (c.flat.grove.seeds eff).Rep C}

theorem refuge (v : c.Valid) (slack : c.Slack) (w : c.flat.grove.Green X) :
    c.flat.Refuge X c.erase :=
  (v.shelters slack w.solvent).refuge

theorem refugeIce (v : c.Valid) (slack : c.Slack) (w : c.flat.grove.Green X) :
    c.flat.Refuge X c.eraseIce :=
  (v.sheltersIce slack w.solvent).refuge

end Clippings.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
