module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Badge marks on packet words survive on roots

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply Filter

variable {I D ι : Type} {M : Machine I} {s : Station I}
  {p : Sheet M.N D} {X : I → Tokens} {m : I → Marker}

lemma Badge.ordRoot (b : Badge s p.box m) (sa : s.Adjusted) (g : FreeParcel s p)
    (w : s.F.White p.tag.width) (r : RootOf s X p.box) :
    OrdMark s p.tag.width X m := by
  have sub : ∀ᶠ i in s.U.f, X i ⊆ p.box.use i :=
    Filter.Eventually.mono r fun _ ⟨j,e⟩ => e.subset.trans (p.box.subset_use _ _)
  have t := g.approaches.congr (z := fun i => (X i).width)
    ((g.term.and r).mono fun _ ⟨v,j,e⟩ => (e.width.trans (v j).2).symm)
  exact {
    white := w
    width := Near.of_approaches sa.pad t
    allowed := g.allowed.mono sub
    trim := sa.trim _ (g.usage.spare.roleSpare.mono sub)
    marked := (Filter.Eventually.and b r).mono fun _ ⟨⟨a,f,_⟩,j,e⟩ =>
      ⟨principal_marked e (a j), f.1⟩
    gate := Filter.Eventually.mono b fun _ e => e.2.2
    plain := Filter.Eventually.mono r fun _ e => e.choose_spec.plain
  }

lemma Voucher.badgeInvoice [AddCommGroup D] {o : Office M D} {k P}
    (v : Voucher s o p k P) (sa : s.Adjusted) :
    Invoice s o p k P where
  parcel := v.parcel
  nonneg := v.white.nonneg
  raises := v.pays.raises
  free := v.pays.free
  blend z _ _ _ a _ r f c :=
    v.pays.blend z c _ _ _ _ a
      (v.badge.choose_spec.ordRoot sa v.parcel v.white r) f

lemma Badge.covers {l : Lamps M} {P : Plate l} {f}
    (b : Badge s p.box m) (sa : s.Adjusted) (g : FreeParcel s p)
    (w : s.F.White p.tag.width) (u : OrdFree s p.tag.width P)
    (rich : Wealth M) (bank : BankZone s.U f) :
    ∀ᶠ i in s.U.f, CoverFees (P i) (f i) (p.box i) := by
  have e : ∀ᶠ i in s.U.f, ∀ X : Tokens,
      (∃ j, Principal (word ((p.box i).term j)) X) → (l i).Free (P i X) := by
    rw [UFrame.eventually_forall]
    intro X
    by_cases r : RootOf s X p.box
    · exact (u _ _ (b.ordRoot sa g w r)).mono fun _ a _ => a
    · unfold RootOf at r
      rw [← Ultrafilter.eventually_not] at r
      exact r.mono fun _ a z => (a z).elim
  filter_upwards [e,bank,g.toClear.onBook w.nonneg] with i h fw ww j
  obtain ⟨v,c⟩ := ticket_spec (rich i) fw (ww j)
  exact ⟨h _ ⟨j,v.principal⟩,c⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
