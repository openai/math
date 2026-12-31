module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageFiber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Large.Net

/-!
# Nets on stage presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory

variable {k Z : Type} [CommRing k] [Group Z] (F : Frame k Z) {c : Context Z}

/-- Net on Y from net downstairs and adjunction. -/
theorem HasNet.stage (h : F.FullAt c) (net : HasNet (F.P.obj c)) :
    HasNet (F.stage false c) :=
  net.map (F.returnHome h) (F.eval c) (F.evalAdj h).unit.app
    (fun f => ((F.evalAdj h).unit.naturality f).symm)

/-- One pair covers the tube in this strong sense. -/
def TubeAnchor (c : Context Z) : Prop :=
  ∃ (V : F.site.Test) (i j : F.idx V ⟶ c), F.Agree true V i j ∧
    ∀ {X : F.site.Test} [Nontrivial X.base.unop] {i' j' : F.idx X ⟶ c},
      F.Agree true X i' j' → ∃ a : X ⟶ V, F.subst a ≫ i = i' ∧ F.subst a ≫ j = j'

private def door {V : F.site.Test} {i j : F.idx V ⟶ c} (h : F.Agree true V i j) :
    F.point true V i ⟶ F.point true V j :=
  F.stageArr (𝟙 V) (by rwa [F.subst_id, Category.id_comp])

/-- Net descends to the separated stage by adding just one tube edge. -/
theorem HasNet.separate (ta : TubeAnchor F c) (net : HasNet (F.stage false c)) :
    HasNet (F.stage true c) := by
  obtain ⟨V, i, j, e, he⟩ := ta
  obtain ⟨w⟩ := net
  let A := F.point false V i
  let B := F.point false V j
  let Q := F.quot c
  let d : Q.obj A ⟶ Q.obj B := door F e
  let up (X : (F.stage true c).Test) := F.point false (F.under X) (F.label X)
  let r X := Q.map (w.r X)
  let t : Edge (Q.obj w.C) := ⟨_, r A, d ≫ r B⟩
  let edge (n : Option w.I) := n.elim t (fun s => (w.edge s).map Q)
  refine HasNet.mk (fun X => r (up X)) edge ?_
  intro L h
  suffices ∀ X Y (f : Q.obj X ⟶ Q.obj Y), L.R (r X) (f ≫ r Y) from
    fun {X Y} => this (up X) (up Y)
  intro X Y f
  rcases subsingleton_or_nontrivial (F.under X).base.unop with hx | hx
  · exact L.empty (PrimeSpectrum.isEmpty_iff_subsingleton.mpr hx) _ _
  let under := F.forget f
  let Z₀ := F.point false (F.under X) (F.subst under ≫ F.label Y)
  let g : Z₀ ⟶ Y := F.stageArr under rfl
  have agree : F.Agree true (F.under X) (F.label X) (F.label Z₀) := F.agrees f
  let z : Q.obj X ⟶ Q.obj Z₀ := door F agree
  have fac : z ≫ Q.map g = f := F.stage_ext (Category.id_comp under)
  obtain ⟨u, ui, uj⟩ := he agree
  let a : X ⟶ A := F.stageArr u ui.symm
  let b : Z₀ ⟶ B := F.stageArr u uj.symm
  have sq : Q.map a ≫ d = z ≫ Q.map b :=
    F.stage_ext ((Category.comp_id u).trans (Category.id_comp u).symm)
  -- Compare through A by a, then through B by b. Middle step: the added edge.
  have left : L.R (r X) (Q.map a ≫ r A) := by
    unfold r
    rw [← Q.map_comp]
    exact w.map_total Q L (fun s => h (some s)) _ _
  have right : L.R (Q.map b ≫ r B) (Q.map g ≫ r Y) := by
    unfold r
    rw [← Q.map_comp, ← Q.map_comp]
    exact w.map_total Q L (fun s => h (some s)) _ _
  have mid : L.R (r A) (d ≫ r B) := h none
  refine L.trans left (L.trans (L.res _ mid) ?_)
  rw [← Category.assoc, sq, ← fac, Category.assoc, Category.assoc]
  exact L.res z right

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
