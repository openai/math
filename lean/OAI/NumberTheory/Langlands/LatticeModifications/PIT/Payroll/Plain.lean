module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Meter.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {i : I} {J : I → Type} {m : I → Marker}


abbrev sift (s : Station I) (p : Lamps M) (m : I → Marker) : Fog I :=
  ⟨s.U,fun i => (p i).film, s.unit m,s.unit_pos m⟩

namespace Meter
variable [Serre.Available.{0}] (g : Meter (Plate p))
variable {B : Kite.Provider M}

/-- Signed cost and plain cost are isomorphic on the sifted fog. -/
lemma franchise {A r x} (w : Anchor s p B) (white : s.F.White x)
    (o : Worn s x m A) (e : Auth s A r) :
    ∃ L, OrdMark s x L m ∧ s.Open L ∧
      Nonempty (IsoA ((sift s p m).fuse.obj (fun i => g.plain i (L i)))
        ((sift s p m).fuse.obj (fun i => g.signed i (A i) (r i)))) := by
  have k := o.mark white
  refine ⟨_, (e.root w.toAdjusted k o.ok.spare).1, ?_, ?_⟩
  · exact o.ok.mono (e.mono fun _ e => e.principal.subset)
  · obtain ⟨a,b⟩ := k.fee w o.ok.spare e
    exact g.conjugate (f := fun i => (p i).eye.map ((r i).map (A i)))
      (fun i P => P.cut i (r i).root) (Mor.isIso_iff.mpr
        ⟨((sift s p m).map_monic_iff _).mpr a, ((sift s p m).map_epic_iff _).mpr b⟩)

open scoped Topology

variable {b : Sheet M.N D} {R : Receipts M b.box}

lemma waive (w : Anchor s p B) (wh : s.F.White b.tag.width) (hb : Marked s m b)
    (hR : Receipts.Valid s.U R)
    (per : ∀ L, OrdMark s b.tag.width L m → s.Open L →
      Small s p m (fun i => g.plain i (L i))) :
    Thin s p (g.claim R) := by
  refine g.thin_of_signed w.full w.toAdjusted hb hR (fun A r a e => ?_)
  refine paid (s.unit_pos m) (weight_nonneg _ _) hb.mass ?_
  obtain ⟨L,k,z,⟨u⟩⟩ := g.franchise w wh a e
  exact ((sift s p m).isZero_of_seam ⟨u.symm⟩).mp
    (((sift s p m).isZero_obj _).mpr (per L k z))

lemma dust (w : Anchor s p B) (wh : s.F.White b.tag.width) (hb : Marked s m b)
    (hR : Receipts.Valid s.U R)
    (dust : Tendsto (fun i => weight M b.box i * s.unit m i) s.U.f (𝓝 0))
    (per : ∀ L, OrdMark s b.tag.width L m → s.Open L →
      ∃ c, ∀ᶠ i in s.U.f, (p i).ν (g.plain i (L i)) / s.unit m i ≤ c) :
    Thin s p (g.claim R) := by
  refine g.thin_of_signed w.full w.toAdjusted hb hR (fun A r a e => ?_)
  obtain ⟨L,k,z,⟨u⟩⟩ := g.franchise w wh a e
  exact pulled_scale (s.unit_pos m) (by
    have := (sift s p m).finite_iff
    simpa using! dust.mul ((sift s p m).tendsto_cost_real _ (((this _).mpr (per L k z)).iso u)))

end Meter

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
