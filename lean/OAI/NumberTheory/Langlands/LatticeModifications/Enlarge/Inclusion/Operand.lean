module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Raster

import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RasterOps
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.Obs

/-!
# Transport and detect readings

At the atoms of a positive test grid we want an arrow to read as a
certain subobject. We can transport both arrows and readings across
comparisons. We can detect: readings identify arrows.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory Pair
open scoped Ac

variable {C D : TriCat.{0}} {K L : Ac.{0}} [Abel K] [Abel L]

/-- The whole arrow reads as the inclusion of the given subobject:
positive at source and target, with the given reading in the heart. -/
structure Inclusion (v : AF C.ac K) {X Y : C.ac} (f : Mor X Y) (S : Sb (v Y)) : Prop where
  source : Above v 0 (C.unpack X) ∧ Below v 0 (C.unpack X)
  target : Above v 0 (C.unpack Y) ∧ Below v 0 (C.unpack Y)
  mono : (v.map f).Monic
  range : (v.map f).range = S

namespace Inclusion

section

variable {v : AF C.ac K} {v' : AF D.ac L}
  {j : C ⥤ D} {t : TriCat.Exact j} {ℓ : AF K L} (e : AI (v.seq ℓ) (t.af.seq v'))
  {X Y : C.ac}

include e

omit [Abel K] [Abel L] in
private theorem shift {x : C} {i : ℤ} (h : IsZeroA (obs v x i)) :
    IsZeroA (obs v' (j.obj x) i) := by
  obtain ⟨a⟩ := t.shift x i
  exact (ℓ.map_isZero h).of_iso ((v'.iso ⟨a.hom,a.inv,a.hom_inv_id,a.inv_hom_id⟩).symm.trans
    (e.app _).symm)

/-- Transport a reading across exact functors, via the given identification
of observation functors at this atom. -/
theorem extend (map : ℓ.Exact) {f : Mor X Y} {S} (h : Inclusion v f S) :
    Inclusion v' (t.af.map f) ((e.app Y).hom.push (ℓ.sub S)) where
  source := ⟨fun _ p => shift e (h.source.1 _ p), fun _ p => shift e (h.source.2 _ p)⟩
  target := ⟨fun _ p => shift e (h.target.1 _ p), fun _ p => shift e (h.target.2 _ p)⟩
  mono := (map.map_monic h.mono).of_iso _ _ (e.natural f)
  range := by
    rw [← h.range, map.sub_range, ← Mor.range_seq]
    change _ = ((v.seq ℓ).map f ≫ₐ _).range
    rw [e.natural, (e.app X).hom_epic.range_seq]
    rfl

/-- In particular, if specified via a wire: use the same subobject
on that wire, via the transported wire identification. -/
theorem extend_wire (map : ℓ.Exact) {f : Mor X Y} {A : Ac.{0}} [Abel A]
    {r : AF A K} {W : A} {u : Mor (r W) (v Y)} {S}
    (h : Inclusion v f (u.push (r.sub S))) :
    Inclusion v' (t.af.map f)
      ((ℓ.map u ≫ₐ (e.app Y).hom).push ((r.seq ℓ).sub S)) := by
  rw [map.rightExact.seq_sub,Mor.seq_push,← map.sub_push]
  exact extend e map h

end

theorem pre {v : AF C.ac K} {X Y X' : C.ac} {f : Mor X Y} {S}
    (h : Inclusion v f S) (i : IsoA X' X) :
    Inclusion v (i.hom ≫ₐ f) S where
  source := ⟨h.source.1.of_iso i.symm.untri, h.source.2.of_iso i.symm.untri⟩
  target := h.target
  mono := by
    rw [AF.map_seq]
    exact (v.iso i).hom_monic.seq h.mono
  range := by
    rw [AF.map_seq]
    exact ((v.iso i).hom_epic.range_seq _).trans h.range

theorem range_iff {v : AF C.ac K} {X Y : C.ac} {Z : K}
    (f : Mor X Y) (u : IsoA Z (v Y)) (S : Sb Z) :
    (v.map f).range = u.hom.push S ↔ u.inv.push (v.map f).range = S := by
  constructor
  · intro h; rw [h, ← Mor.seq_push, u.hom_inv, Mor.aid_push]
  · intro h; rw [← h, ← Mor.seq_push, u.inv_hom, Mor.aid_push]

variable {ι : Type} {d : ι → ℕ} [Finite ι] {p : Panel d} {r : Raster p C K}
  {b : Budget} {X Y Z : C.ac} {f : Mor X Z} {g : Mor Y Z} {S : ∀ i, Sb (r.view i Z)}

theorem monoGrid (h : ∀ i, Inclusion (r.view i) f (S i)) : (r.screen b).grid.Mono f :=
  ⟨(Raster.pos ..).mpr fun i => (h i).source,
    (Raster.pos ..).mpr fun i => (h i).target,
    fun _ => (bipro.monic_map_iff _).mpr fun _ => (h _).mono⟩

theorem detect (k : (r.screen b).grid.Good) (h : ∀ i, Inclusion (r.view i) f (S i))
    (l : ∀ i, Inclusion (r.view i) g (S i)) :
    ∃ e : IsoA X Y, e.hom ≫ₐ g = f := by
  refine k.mono_iso (monoGrid l) (monoGrid h) fun _ => ?_
  change (bipro.map _).range = (bipro.map _).range
  rw [bipro.range_map,bipro.range_map]
  exact congrArg _ (funext fun _ => (h _).range.trans (l _).range.symm)

end Inclusion
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
