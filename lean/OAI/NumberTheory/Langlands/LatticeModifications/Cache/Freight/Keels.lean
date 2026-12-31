module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Level.Spangle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Float

/-! Level operations for stamped flights. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine
variable {s : PIT.Station I} {D : Type} [AddCommGroup D]
variable {a b : Stamp M} {p q p' : Sheet M.N D}

theorem fit_fresh {p : Batch M.N} (u : a.Fits s p) : Fresh s.U p a.batch := by
  rw [Fresh, Stamp.use]; exact Station.Before.disjoint u

namespace Flight
variable (w : Flight s a p q)
include w

omit [AddCommGroup D] in
theorem first : Fresh s.U p.box a.batch := fit_fresh w.left

theorem clean : a.batch.Clean s.U := (w.scale.marked (D := D)).clean

theorem last : Fresh s.U (a.batch.mul p.box) q.box :=
  by
    filter_upwards [w.clean.use_mul w.load.left.clean, fit_fresh w.right, w.load.fresh]
      with _ h g k using (Finset.disjoint_union_left.mpr ⟨g.symm,k⟩).mono_left h

variable [TowKit] {L : Lamps M}

theorem kick (k : Aboard s L) (u : Flight s b p q)
    (e : a.mark = b.mark) {f : Tape M a.batch b.batch} (g : f.Glides s.U) :
    Even s L (p.tag.width + q.tag.width) a.mark ((f.wr p.box).wr q.box) := by
  refine Level.even k ⟨_,_,_,w.swell,e.symm ▸ u.swell,.of_forall fun _ => le_rfl⟩ ?_
  exact (g.wr w.load.left.clean
    (w.first.mono fun _ h => h.symm)
    (u.first.mono fun _ h => h.symm)).wr w.load.right.clean w.last u.last

theorem rise (k : Aboard s L) (u : Flight s a p' q)
    (e : p.tag.width = p'.tag.width) (m : rank M s.U p.box = rank M s.U p'.box)
    (le : ∀ᶠ i in s.U.f, p.tag.year i ≤ p'.tag.year i)
    {f : Tape M p.box p'.box} (g : f.Glides s.U) :
    Even s L (p.tag.width + q.tag.width) a.mark ((f.wl a.batch).wr q.box) := by
  have h := u.swell
  rw [← e, ← m] at h
  refine Level.even k ⟨_,_,_,w.swell,h,le.mono fun _ h => add_le_add_left h _⟩ ?_
  refine Tape.Glides.wr ?_ w.load.right.clean w.last u.last
  filter_upwards [g,w.clean,w.first,u.first] with _ t c l r
  exact pierKit.wl _ t c (Finset.disjoint_union_left.mpr ⟨l,r⟩).symm

