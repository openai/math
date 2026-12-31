module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Regear
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tint
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.CoatDefs

/-!
# Repainting probes for the smaller inclusion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply PIT
open scoped Ac

namespace Filament

variable {B : Bench} {R S : Graded B.N Grade} (f : Filament R S)
  {a b c : Atom B.N Grade} {p q r : Pkt B.N Grade}

private abbrev pushEntry : Ent R B.A a b →+ Ent S B.A a b where
  toFun := f.ent
  map_zero' := f.ent_zero
  map_add' := f.car_add

private abbrev pushMat : Mat R B.A p q →+ Mat S B.A p q where
  toFun := f.mat
  map_zero' := Mat.ext fun _ _ => f.ent_zero
  map_add' _ _ := Mat.ext fun _ _ => f.car_add ..

variable {f} (h : f.Law)
include h

lemma Law.ent_seq (x : Ent R B.A a b) (y : Ent R B.A b c) :
    f.ent (x.seq y) = (f.ent x).seq (f.ent y) :=
  Car.push_thenTo (f.hom h) _ _ _

lemma Law.mat_seq (x : Mat R B.A p q) (y : Mat R B.A q r) :
    f.mat (x.seq y) = (f.mat x).seq (f.mat y) := by
  apply Mat.ext
  intro i j
  rw [mat_at, Mat.seq_at, Mat.seq_at]
  change f.pushEntry _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => h.ent_seq ..

lemma Law.mat_id : f.mat (Mat.id R B.A p) = Mat.id S B.A p := by
  apply Mat.ext
  intro i j
  rw [mat_at]
  by_cases e : i = j
  · subst j; simp only [Mat.at, Mat.id, Mat.rows, onlyAt_same, h.ent_id]
  · simp only [Mat.at, Mat.id, Mat.rows, onlyAt_ne _ _ e, ent_zero]

end Filament

namespace PIT

variable {B : Bench} {R S : Graded B.N Grade} {f : Filament R S}
  {J : Type} {n : ℕ}

namespace Rack.Frame

variable (x : Rack.Frame R J)

private abbrev Grab (S : Graded B.N Grade) :=
  ∀ w : Finset J, Car S B.A (deg (w.biUnion x.word)) x.ped x.ped

private abbrev repaint (g : x.Grab S) : Rack.Frame S J := {x with grab := g}

private theorem take_repaint (g : x.Grab S) (hg : ∀ w, g w = f.car (x.grab w))
    (w d) : (x.repaint g).take w d = f.car (x.take w d) := by
  classical
  unfold take
  change (if h : deg (w.biUnion x.word) = d then (g w).regrade h else 0) = _
  split
  · rw [hg, Filament.car_regrade]
  · rw [Filament.car_zero]

end Rack.Frame

namespace Grid.Frame

variable (x : Grid.Frame R n)

private abbrev repaint (g : x.rack.Grab S) : Grid.Frame S n :=
  {x with rack := x.rack.repaint g}

private theorem path_repaint (h : f.Law)
    (g : x.rack.Grab S) (hg : ∀ w, g w = f.car (x.rack.grab w))
    (t s v) :
    (x.repaint g).path t s v = f.mat (x.path t s v) := by
  apply Mat.ext
  intro u w
  rw [Filament.mat_at]
  unfold Mat.at path
  split
  · rw [h.ent_wl]
    exact congrArg (fun e => Ent.wl x.peg e) (x.rack.take_repaint g hg _ _)
  · rw [Filament.ent_zero]

end Grid.Frame

open _root_.CategoryTheory Probe

variable {σ : Type} {d : σ → ℕ}

namespace Atlas.Frame

variable (x : Atlas.Frame R d)

private abbrev repaint (g : ∀ a, (x.axis a).rack.Grab S) : Atlas.Frame S d :=
  {x with axis := fun a => (x.axis a).repaint (g a)}

private theorem cross_repaint (h : f.Law) (g : ∀ a, (x.axis a).rack.Grab S)
    (hg : ∀ a w, g a w = f.car ((x.axis a).rack.grab w))
    {u v} (m : Monom d u v) (l : List σ) :
    (x.repaint g).crossList m l = f.mat (x.crossList m l) := by
  induction l with
  | nil => erw [crossList, crossList, h.mat_id]; rfl
  | cons a l ih =>
    erw [crossList, crossList, h.mat_seq, h.mat_wl, h.mat_wr, ih,
      (x.axis a).path_repaint h (g a) (hg a)]
    rfl

private theorem arrow_repaint [Finite σ] (h : f.Law)
    (g : ∀ a, (x.axis a).rack.Grab S) (hg : ∀ a w, g a w = f.car ((x.axis a).rack.grab w))
    {u v} (e : bundle d u ⟶ bundle d v) :
    (x.repaint g).arrow e = f.mat (x.arrow e) := by
  change _ = f.pushMat _
  induction e using Line.induction with
  | zero => erw [map_zero, map_zero]
  | add _ _ a b => erw [map_add, map_add, map_add, a, b]
  | smul _ _ a => erw [map_smul, map_smul, map_rat_smul, a]
  | edge m =>
    rw [arrow_edge, arrow_edge]
    exact x.cross_repaint h g hg m _

end Atlas.Frame

variable [TintLaw] [Finite σ]

private lemma grab_repaint [Finite J] {β : Type} [Finite β]
    (P : Panel R J β) (h : f.Law) (d : β) (w : Finset J) :
    (P.dye f.app).grab d w = f.car (P.grab d w) := by
  let := Fintype.ofFinite J
  have e := TintLaw.grab (B := B) P f.app (Finset.univ.biUnion P.word) d w
    ⟨h.unit, fun e _ _ => h.mul e⟩
    (fun j _ hj => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
  apply Car.ext
  erw [← e, Filament.arr_car]
  rfl

namespace Forge.Wheel

variable {I : Type} {M : Machine I} {p : σ → Forge M}
  (x : Wheel p) {r : M.Revision} (g : M.Seam r) (q : Revisions p r)

lemma reel_sews {U : UFrame I} (h : ∀ᶠ i in U.f, (g i).Law)
    {a b} (e : a ⟶ b) :
    g.Sews U (x.reel.map e)
      (without_expected_type (x.dye (fun i => (g i).app) q).reel.map e) := by
  let y := x.dye (fun i => (g i).app) q
  filter_upwards [h] with i hi j
  exact (x.atlas.frame i j).arrow_repaint hi
    (fun t => ((y.atlas.frame i j).axis t).rack.grab)
    (fun t w => grab_repaint (x t i).panel hi ((p t).net.select i j) w)
    e

end Forge.Wheel
end PIT
end OAI.NumberTheory.Langlands.LatticeModifications
