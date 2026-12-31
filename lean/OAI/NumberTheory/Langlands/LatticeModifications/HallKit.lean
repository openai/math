module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.IgniteBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Equivalent

/-! # Resolution on a wire palette -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Filter _root_.CategoryTheory DG

-- Keep projection costs down
set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {K : Ac.{0}} [Tensor K]

namespace Lot

variable (x : Lot K I)

/-- Spectator palette rivals the full bench. -/
structure Varied : Prop where
  wide : ∀ᶠ i in x.U.f, ∀ a, ∃ w,
    (x.M.bench i).rank ((x.wires i).obj w) = (x.M.bench i).rank a
  basic : x.hedge.Basic

structure Like (v : Grain x.M.N) (w : Grain (fun _ : I => K)) : Prop where
  tokens : v.w = w.w
  width : v.width = w.width
  rank : ∀ᶠ i in x.U.f,
    (x.M.bench i).rank ((x.grain w).aux i) = (x.M.bench i).rank (v.aux i)

variable {x}

theorem Varied.like (h : x.Varied) (v : Grain x.M.N) :
    ∃ w, x.Like v w := by
  obtain ⟨s,hs,w⟩ := eventually_iff_exists_mem.mp <|
    h.wide.mono fun i k => k (v.aux i)
  choose! b e using w
  exact ⟨⟨v.w,v.width,b⟩,rfl,rfl,
    (eventually_mem_set.mpr hs).mono fun i j => e i j⟩


theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Grown.replace {M : Machine I} {H : Hedge M}
    {a b : Grain M.N} (h : H.Grown a) (e : a.w = b.w) (j : a.width = b.width)
    (r : ∀ᶠ i in H.st.U.f,
      (M.bench i).rank (b.aux i) = (M.bench i).rank (a.aux i)) :
    H.Grown b :=
  let ⟨_,p⟩ := h.bound
  ⟨e ▸ h.usage,e ▸ j ▸ h.width, _,(r.and p).mono fun _ v => v.1.le.trans v.2⟩

theorem Varied.matchCore (h : x.Varied) (i : x.grove.V) :
    ∃ j : x.core.V, x.Like i.val j.val := by
  obtain ⟨_,l⟩ := h.like i.val
  exact ⟨⟨_,i.property.replace l.tokens l.width l.rank⟩,l⟩

theorem Like.exchange {i j} (l : x.Like i j) (h : x.Varied) :
    Nonempty (x.hedge.Exchange (x.grain j) i) :=
  h.basic.exchange l.tokens.symm l.rank

theorem Varied.equivCore (h : x.Varied) :
    x.grove.Equivalent x.includeGraph where
  coherent := h.basic.coherent
  surj _ _ f := ⟨f,rfl⟩
  ess i :=
    let ⟨_,l⟩ := h.matchCore i
    ⟨_,l.exchange h⟩

end Lot

namespace Screen
variable {ι D : Type} [AddCommGroup D] {eff : D → Prop}
  {L : Lab ι} {x : Lot K I}
  (A : Screen x eff L) (m : Seal.Mode)

/-- Use via Playbill.Production on the very same scene.
Fields directly ready, tiny, plants, quiet. -/
structure Fertile : Prop where
  ready : A.scene.Ready
  tiny : A.scene.Tiny m
  quiet : (A.gen m).Quiet
  plants (d : D) : x.grove.Plants ((A.gen m).row d)

namespace Fertile
variable {A m} (p : A.Fertile m)
include p

theorem same_col (v : x.Varied) (i : x.grove.V) :
    ∃ j : x.core.V, x.Like i.val j.val ∧
      Nonempty ((A.key m).col j ≅ (A.gen m).col i) :=
  let ⟨j,l⟩ := v.matchCore i
  let pp := Grove.curry_plants p.quiet p.plants
  ⟨_,l, (l.exchange v).map (pp.iso (i:=x.includeGraph.obj j)
    (j:=i) v.basic.coherent)⟩

theorem resolves (v : x.Varied) :
    (A.gen m).Resolves (x.take eff) :=
  Graph.Rep.resolves_box p.quiet (v.equivCore.resolves <|
    Grove.curry_plants p.quiet p.plants)

theorem dense [SealLaw] (v : x.Varied) :
    A.Dense m :=
  ⟨p.ready,_,p.ready.crop m (x.take eff),
    Scene.dense _ p.ready p.tiny (p.resolves v)⟩


end Fertile
end Screen
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
