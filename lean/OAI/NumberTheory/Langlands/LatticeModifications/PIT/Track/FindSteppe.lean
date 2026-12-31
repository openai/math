module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Arsenal

/-!
Finding a base site
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track

open Supply Band Filter Cube Tariff
variable {I : Type} {s : Station I} {x : Qty} {Y : I → Tokens}

theorem find_steppe {r} (k : s.Adjusted) (y : Usage s.U s.K s.F r Y) (hx : s.F.supports x) :
    ∃ A m, Foot s x A m ∧ s.Open A ∧ Fits s A m Y := by
  obtain ⟨l,h⟩ := k.stock.has_heading
  let m i := (l i).last s.F
  let X i := (m i).word
  have g := h.leading.finalMarker
  have late := g.later Y y.spare y.valid
  obtain ⟨_,o⟩ := k.stock.has_opening
  obtain ⟨B,u,b⟩ := o.signedAmmo ManyRoles.univ y.spare.roleSpare hx
  let A := addenda B X
  have valid : ∀ᶠ i in s.U.f, Disjoint (A i) (Y i) ∧
      (s.K i).Marked (A i) (m i) ∧ (m i).For s.F ∧ s.Gate (m i) ∧ (A i).width = x := by
    filter_upwards [g.valid,late,b,h.1.eventually (eventually_ge_atTop s.batch)]
      with i gm yl b n
    have mb := b.2.2.2 (m i) gm.2
    exact ⟨Finset.disjoint_union_left.mpr ⟨b.1.symm,yl.disjoint.symm⟩,
      mb.marked,gm.1,fun _ => n,by
        unfold A X addenda
        rw [Tokens.width_union mb.disjoint,b.2.2.1,Marker.width,add_zero]⟩
  have allow : Allowed s.U s.K s.F X :=
    ⟨g.valid.mono (fun _ v => v.2),g.valid.mono fun _ v => v.1.2.2⟩
  have a : s.Open A := Station.Open.union ⟨u.spare.roleSpare,u.regular⟩
    ⟨g.roleSpare,g.valid.mono fun _ v => v.1.regular⟩
  exact ⟨A,m,
    ⟨Near.from_approach ((Approaches.const hx).congr
        (valid.mono fun _ v => v.2.2.2.2.symm)) k.pad,
      u.toAllowed.union allow,valid.mono (fun _ v => ⟨v.2.1,v.2.2.1,v.2.2.2.1⟩),
      k.trim _ a.spare⟩,
    a,⟨valid.mono (fun _ v => v.1),late⟩⟩

variable {M : Machine I}

theorem find_peer {r} (k : s.Adjusted) (w : Wealth M) (y : Usage s.U s.K s.F r Y)
    (hx : s.F.White x) :
    ∃ A m, OrdMark s x A m ∧ s.Open A ∧ Fits s A m Y := by
  obtain ⟨A,m,f,u,p⟩ := find_steppe k y hx.supports
  have b := steppe_of_foot f u p
  have a : Site s x A m := ⟨⟨hx,b.width,b.allowed,b.marked,b.gate,f.trim⟩,u⟩
  obtain ⟨_,e⟩ := a.auth w
  exact ⟨_,m,a.ord k e,(a.root k e).use, fits_left p (base_sub e)⟩

end Track

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
