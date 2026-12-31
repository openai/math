module

public import OAI.NumberTheory.Langlands.Price.Bonded
public import OAI.NumberTheory.Langlands.LatticeModifications.LampSquare
public import OAI.NumberTheory.Langlands.Probe.SubLine.Discrete
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-! One-price comparison, rigidified on all live arrows. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe Filter

variable {σ : Type} {d : σ → ℕ} {M : Metal} [Fintype σ] [SubLine.PatchAPI.{0}]

lemma Metal.lit_noNeg {X Y} (x : (M.portrait d).Lit X) (y : (M.portrait d).Lit Y) :
    (M.probe d).NoNeg X Y := by
  obtain ⟨a,p⟩ := eventually_atTop.mp (eventually_map.mp (x.and y))
  exact (SubLine.Patch.tail a .rfl).noNeg fun b hb c hc => (p b hb).1.noNeg (p c hc).2


variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode} {D : DGCat.{0}}
  {G : Graph} {R : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep D.Obj}
  {z : G.Rep (A.sec m).C.Obj}
  {F : (A.sec m).C ⟶ D}
  {J : Light (A.sec m).C M d} {K : Light D M d}

-- Composite diagram-components
set_option backward.isDefEq.lazyProjDelta false in
/-- Calibrated lamp square with one price. -/
theorem Light.Frame.bondSquare [PrismLaw] (v : M.Good)
    (w : z.post F.h ≅ g) (pos : (M.portrait d).Positive R)
    (x : Light.Frame J R z) (y : Light.Frame K R g)
    {P : Price (A.sec m).C.triCat} {Q : Price (M.probe d).triCat}
    (b : P.Bonded z) (c : Q.DirectComplete)
    (f : P.MapBounded Q J.h)
    (k : P.MapBounded Q (F ≫ K).h) :
    (F ≫ K = J) ∧ Nonempty (LampSquare w x y) := by
  let d₀ := F.hComp K
  let a := z.postIso d₀ ≪≫ Graph.Rep.isoPost w K.h
  let r : Light.Frame (F ≫ K) R z := y.ofIso (Graph.Rep.isoPost a _)
  have t := PrismLaw.clean d v
  have l (i) := t.lit pos (r.vertex i)
  obtain ⟨e,he⟩ := t.agree pos r x
  obtain ⟨u,hu⟩ := b.lift_iso c k f (fun i j => Metal.lit_noNeg (l i) (l j)) e
  constructor
  · rw [← DMap.mk_rep (F ≫ K), ← DMap.mk_rep J]
    exact DMap.mk_eq.mpr ⟨u⟩
  refine ⟨⟨d₀.symm ≪≫ isoH u, fun i h s => ?_⟩⟩
  change (M.atLine h).map ((d₀.app _).inv ≫ atV u.hom (z.obj i)) ≫ _ = _
  erw [hu, Functor.map_comp, Category.assoc]
  let j := (M.atLine h).mapIso (d₀.app (z.obj i))
  change j.inv ≫ _ = _
  rw [Iso.inv_comp_eq]
  refine (he i h s).trans ?_
  change (M.atLine h).map ((d₀.app _).hom ≫ K.h.map (w.hom.app i)) ≫ (y.iso i h s).hom = _
  rw [Functor.map_comp,Category.assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications
