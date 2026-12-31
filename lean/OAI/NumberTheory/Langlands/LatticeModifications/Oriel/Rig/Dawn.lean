module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Bino

/-! # Dawn clarity at offset -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP Flight
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

-- DG-deferred lights.
set_option backward.isDefEq.lazyProjDelta false


namespace Rig

variable (r : Rig t U F a m b s c z d)


variable (w : (x.scene U F m).seed.Obj) {y : ℚ} (hy : 0 ≤ y)

variable {u : σ → ℚ} {p : knot t U F a m} (i : r.Lens u p)

abbrev portal :=
  (sight r.j u).mapIso (Graph.Rep.isoAt r.V w) ≪≫ i.app _

/-- Transport of the edge across a point's lens. -/
lemma align :
    (sight r.j u).map (r.edge w hy) ≫ (r.portal w i).hom =
      (i.app _).hom ≫ r.glass.map ((r.viewer p).map (rises w hy)) := by
  refine Eq.trans ?_ (i.hom.naturality (rises w hy))
  unfold edge Oriel.edge
  erw [Functor.map_comp, Category.assoc]
  congr 1
  exact Iso.inv_hom_id_assoc ((sight r.j u).mapIso (Graph.Rep.isoAt r.V w)) _


variable [PackLaw]

lemma silver_display : r.Y.metal.price.Display r.metal.price r.glass :=
  DMap.shows_one.mp (r.good.metal.shows_pack (U := UFrame.omega))

include i

lemma clear (h : Bino w y p) :
    Green r.metal ((sight r.j u).map (r.edge w hy)) :=
  Green.transfer (r.portal w i) ⟨i.app _, r.align w hy i⟩
    (Green.map r.silver_display (green_ease r.v r.S w hy p h.paid h.free h.zero r.good))

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
