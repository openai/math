module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Facets
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch.WatchSoft
import OAI.NumberTheory.Langlands.LatticeModifications.Bask

/-!
# Sharp positive grids on watches

Take a pencil of unit stencil (one width direction), plate and
zeroth-cohomology functor. Evaluations and pencil arrows give a
raster in an abelian category.

Say the probe price point sets a redeemable fee, even at the boundary,
and that the plate has sharp shape per `Facets`. Then this raster
projects the redeemed price.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch

open _root_.CategoryTheory DG Probe Pair Illum

-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

open scoped Ac

variable {ι : Type} [Fintype ι] {S : Test ι} {G : Graph}
  {d : ι → ℕ} {M : Metal} {R : Roll G S.Packet M.C.Obj} {E : Ac.{0}}
  {s : Lab.Stencil Unit ι} {n : ℕ}

section

variable {C : DGCat.{0}} [Stable C] {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}
  (w : Watch d M R p g)

abbrev snap (H : AF M.C.triCat.ac E) (x : S.Packet) : AF C.triCat.ac E :=
  (acFunctor (w.view.h ⋙ (S.atPacket M.C x).h)).seq H

abbrev snapArrow (H : AF M.C.triCat.ac E) {x y : S.Packet} (f : x ⟶ y) :
    AT (w.snap H x) (w.snap H y) where
  app a := H.map ((w.arrow f).app a)
  natural g := by
    change H.map _ ≫ₐ _ = _ ≫ₐ H.map _
    erw [← H.map_seq, ← H.map_seq]
    exact congrArg H.map ((w.arrow f).naturality g.untri)

variable (P : S.Pencil (one n) s) {pad : ℕ} (a : Plate n pad)

abbrev raster (H : AF M.C.triCat.ac E) : Raster a.panel C.triCat E where
  view x := w.snap H (P.f.obj (ln n (a.grade x)))
  edge t k j i := w.snapArrow H (P.f.map (a.cross t k j i))

variable [CanvasLaw]

lemma agrees (e : TriCat.Exact (w.flame P).h) (H : AF M.C.triCat.ac E) :
    (w.raster P a H).Agrees (a.draw e H) := by
  refine ⟨fun x => ⟨fun X =>
    H.iso (acIso ((w.traceIso P (ln n (a.grade x))).symm.app X)), fun f => ?_⟩,
    fun t k j i X => ?_⟩
  · change H.map _ ≫ₐ H.map _ = H.map _ ≫ₐ H.map _
    rw [← H.map_seq, ← H.map_seq]
    exact congrArg H.map ((w.traceIso P (ln n (a.grade x))).inv.naturality f.untri)
  · change H.map _ ≫ₐ H.map _ = H.map _ ≫ₐ H.map _
    erw [← H.map_seq, ← H.map_seq]
    exact congrArg H.map (((w.sightIso P).inv.app X).naturality (a.cross t k j i))

end

variable {V : Lab.Venue (Lab.orthant ι)} {g : G.Rep V.C.Obj}
  (w : Watch d M R V.P.price g) (P : S.Pencil (one n) s)
  [CanvasLaw] [Test.RFLaw]
  [Abel E] [Measured E]
  {k : ℕ} {K : ℝ} {b : ℕ → Budget} {a : Plate n 0} {z : ℂ} {q : ι → ℂ}

/-- The evaluation raster at a sharp grid projects the redeemed price. -/
lemma projects (y : M.Good) (v : Fuel d S) (t : V.P.Bench k)
    (h : Facets n K b) (e : a.budget = b a.top) (c : SharpGrid K 0 a.step a.top z)
    (r : V.P.Redeems (s.route (pt z)) q)
    (m : s.route (pt z) ∈ (Lab.orthant ι).ctube)
    {H : AF M.C.triCat.ac E} (u : M.price.Zeroth H) :
    ((w.raster P a H).screen a.budget).Projects (V.P.price q) := by
  have high : pt z ∈ upper :=
    fun _ => lt_of_lt_of_le (mul_pos h.pos (by exact_mod_cast c.step)) c.high
  have disp := (w.softly P y v t).display t r high m y
  exact h.projects e c u disp (w.agrees P a disp.exact H)

end OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch
