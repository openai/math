module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch.Projects
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Inlet

import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Inclusion.Operand
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.PairSamples

/-!
# Sharp grids detect positive subobjects

Suppose an arrow evaluates on the grid as pure monic (e.g. a subobject).
Then the arrow into this target is determined, up to isomorphism, by
these evaluations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Oriel
open scoped Ac

namespace Metal

variable (M : Metal) {X Y X' Y' : M.C.Obj}

/-- Pure of phase zero; monic on zeroth cohomology. -/
structure Dawn (f : X ⟶ Y) : Prop where
  source : M.price.Icc 0 0 X
  target : M.price.Icc 0 0 Y
  mono : (M.price.Hmap (-1/2) f).Monic

namespace Dawn

variable {M} {f : X ⟶ Y}

lemma of_iso {g : X' ⟶ Y'} (h : M.Dawn f)
    (a : X ≅ X') (b : Y ≅ Y') (e : f ≫ b.hom = a.hom ≫ g) :
    M.Dawn g := by
  refine ⟨⟨fun _ l => M.price.high_iso (h.source.1 l) a, M.price.low_iso h.source.2 a⟩,
    ⟨fun _ l => M.price.high_iso (h.target.1 l) b, M.price.low_iso h.target.2 b⟩,
    h.mono.of_iso ((M.price.coh _).iso (acIso a)) ((M.price.coh _).iso (acIso b)) ?_⟩
  simpa only [M.price.Hmap_comp] using! congrArg (M.price.Hmap (-1/2)) e

lemma of_same {g : X' ⟶ Y} (h : M.Dawn f) (e : Same f g) : M.Dawn g := by
  obtain ⟨i,rfl⟩ := e
  exact h.of_iso i (.refl _) (Category.comp_id _)

lemma cancel (i : Y ≅ Y') (h : M.Dawn (f ≫ i.hom)) : M.Dawn f :=
  h.of_iso (.refl _) i.symm (by simp)

private lemma image {g : X' ⟶ Y} (e : Same f g) :
    (M.price.Hmap (-1/2) f).range = (M.price.Hmap (-1/2) g).range := by
  obtain ⟨i,rfl⟩ := e
  rw [M.price.Hmap_comp]
  exact ((M.price.coh _).iso (acIso i)).hom_epic.range_seq _

end Dawn
end Metal

lemma Mint.Good.dawn {H : Heart} {M : Mint H} {r} (h : M.Good r)
    {X Y : H.C} {f : Mor X Y} (m : f.Monic) :
    M.metal.Dawn (M.up.map f) :=
  ⟨h.metal.integral.pure_iHeart _, h.metal.integral.pure_iHeart _,
    (h.exact.map_monic m).of_iso _ _ (M.metal.price.Hiso_nat ..)⟩

open Pair Probe

namespace Licence.Watch

variable {ι : Type} [Fintype ι] {S : Test ι} {G : Graph}
  {d : ι → ℕ} {M : Metal} {R : Roll G S.Packet M.C.Obj} {s : Lab.Stencil Unit ι} {n : ℕ}

section

variable {C : DGCat.{0}} [Stable C] {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}
  (w : Watch d M R p g)

/-- A detecting set of packets. -/
def Detects (T : Set S.Packet) : Prop :=
  ∀ ⦃X Y Z : C.Obj⦄ ⦃f : X ⟶ Z⦄ ⦃k : Y ⟶ Z⦄,
  (∀ x ∈ T, M.Dawn ((w.seen x).map f) ∧ Same ((w.seen x).map f) ((w.seen x).map k)) →
  Same f k

variable (P : S.Pencil (one n) s) {pad : ℕ} (a : Plate n pad)

private abbrev hours := w.raster P a (M.price.coh (-1/2))

private lemma pure (y : M.Good) (i) (X : C.Obj)
    (h : M.price.Icc 0 0 ((w.seen (P.f.obj (ln n (a.grade i)))).obj X)) :
    Above ((w.hours P a).view i) 0 (show C.triCat from X) ∧
    Below ((w.hours P a).view i) 0 (show C.triCat from X) := by
  let := y.integral.iMeasured
  have t := w.view.exact.comp (S.atPacket M.C (P.f.obj (ln n (a.grade i)))).exact
  have u := y.integral.iMeasured_zeroth
  exact ⟨(u.ge_pre t).mpr h.1, (u.low_pre t).mpr h.2⟩

private lemma detects_of_good (y : M.Good)
    (j : ((w.hours P a).screen a.budget).grid.Good)
    {T} (t : ∀ i, P.f.obj (ln n (a.grade i)) ∈ T) : w.Detects T := by
  intro X Y Z f k e
  let S i := (((w.hours P a).view i).map (C.triCat.packMor k)).range
  obtain ⟨i,h⟩ := Enlarge.Inclusion.detect (S := S)
    (f := C.triCat.packMor f) (g := C.triCat.packMor k) j (fun i =>
      let d := e _ (t i)
      ⟨w.pure P a y i _ d.1.source, w.pure P a y i _ d.1.target,
        d.1.mono, Metal.Dawn.image d.2⟩)
    (fun i =>
      let d := (e _ (t i)).1.of_same (e _ (t i)).2
      ⟨w.pure P a y i _ d.source, w.pure P a y i _ d.target, d.mono, rfl⟩)
  exact ⟨i.untri,h.symm⟩

end

open Illum
variable {V : Lab.Venue (Lab.orthant ι)} {g : G.Rep V.C.Obj}
  (w : Watch d M R V.P.price g) (P : S.Pencil (one n) s)
  [CanvasLaw] [Test.RFLaw]
  {k : ℕ} {K : ℝ} {b : ℕ → Budget} {a : Plate n 0} {z : ℂ} {q : ι → ℂ}

lemma detects (y : M.Good) (v : Fuel d S) (bench : V.P.Bench k)
    (h : Facets n K b) (e : a.budget = b a.top) (c : SharpGrid K 0 a.step a.top z)
    (r : V.P.Redeems (s.route (pt z)) q)
    (m : s.route (pt z) ∈ (Lab.orthant ι).ctube)
    {T} (t : ∀ i, P.f.obj (ln n (a.grade i)) ∈ T) : w.Detects T := by
  let := y.integral.iMeasured
  have j := w.projects P y v bench h e c r m y.integral.iMeasured_zeroth
  exact w.detects_of_good P a y j.good t

end Licence.Watch
end OAI.NumberTheory.Langlands.LatticeModifications
