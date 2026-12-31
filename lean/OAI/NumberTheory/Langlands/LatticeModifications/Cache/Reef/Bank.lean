module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DialGlass

/-!
# Prices and fixture of the harbor

Use the graph of clips. It is resolving by greenery, even after
projecting to ungraded generators. Restrict the Mirror river to it.
Mirror and stock give the price guarantees in the BUPs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Supply PIT Emission DG _root_.CategoryTheory Seawall Stand Filter

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {π : (W.bind Z).Reindex U} {h : Perch x U F G m}

variable {q : Tracer x π m} {d : Ink x π m}

set_option backward.isDefEq.lazyProjDelta false -- cheaper defeq on the alias-heavy seams

lemma Mirror.fair [Price.InitialAPI] [Lab.BookLaw]
    (c : Mirror F q d) {z} (hz : z ∈ F.cone.tube) :
    Fair (sea x π F m) ((venue x U F m).P.price z)
      (fun i => (venue (yr x π i) (Z i) F (mr π m i)).P.price z)
      (dive x π F m) := by
  obtain ⟨_,h⟩ := c.stock
  have p := h.inPrint
  have e : (x.repeatBook π F m .direct).book.P.price z = (p.family_matches hz).fare :=
    p.family_price hz
  refine ⟨p.family_matches hz,?_,?_⟩
  · rw [← e]
    exact DMap.shows_one.mp (c.shows hz)
  · rw [← e]
    exact (p.complete hz).directComplete

variable (π h)

abbrev berth := (h.ex.clips π F m).grove.graph
abbrev lands : (berth π h).Map h.net := (h.ex.clips π F m).erase
abbrev slip i : (berth π h).Dap (slice π h i).net := (h.ex.clips π F m).clip i

private abbrev cross {v w} (e : (berth π h).edge v w) :
    (cgraph h.ex π F m).edge (v,0) (w,0) := .horizontal (H := relief F.plainHead.eff) e (0 : Idle)

theorem riverX (c : Mirror (x := h.ex) F (π := π) (m := m) q d) :
    Nonempty ((tankX π h).Inlet (slip π h) (fun i => (slice π h i).posGen)
      ((h.posGen.pre (lands π h)).post (fx π h).h)) :=
  ⟨{
    total := {
      ok v := c.river.total.ok (v,0)
      has e := c.river.total.has (cross π h e)
    }
    moor v := c.river.moor (v,0)
    haul e := c.river.haul (cross π h e)
    sees e := c.river.sees (cross π h e)
  }⟩

section fixture

variable {I' : Type} {M : Machine I'} {H : Hedge M} {J : Graph} {j : J.Map H.grove.graph}
    {C : Type} [SmallCategory C] [Preadditive C] {X : H.grove.graph.Rep C}

omit [Serre.Available] in
private theorem shelter (h : H.Shelters X j) : Fixture H.grove X j where
  resolves := h.resolves
  zigzag v := by
    have bolt {v w} (e : H.grove.graph.edge v w) (aux : v.val.aux = w.val.aux)
        (width : v.val.width = w.val.width) (i : IsIso (X.map e)) : Bolted H.grove X e := by
      refine ⟨i,width,?_⟩
      change Tendsto (fun i => (M.bench i).rank (v.val.aux i) -
        (M.bench i).rank (w.val.aux i)) _ _
      simp only [aux,sub_self]
      exact tendsto_const_nhds
    obtain ⟨k,b,e,f,p,q,r,s,u,t⟩ := h.reach v
    exact ⟨k,.trans _ b _ (.rel _ _ ⟨_,bolt e p q u⟩)
      (.symm _ _ (.rel _ _ ⟨_,bolt f r s t⟩))⟩

end fixture

theorem lands_fixture [EdenLaw] {p s} (a : h.ex.Choir π p s F m) :
    Fixture h.hedgeX.grove h.posGen (lands π h) := by
  have g := a.full.choose_spec.green .direct
  obtain ⟨_,t,r⟩ := g.turnip
  have s : (h.ex.clips π F m).flat.Solvent h.posGen :=
    ⟨g.basic,g.soil,g.plants 0,_,t 0,r⟩
  exact shelter ((h.ex.clips_valid π F m).shelters a.slack s)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
