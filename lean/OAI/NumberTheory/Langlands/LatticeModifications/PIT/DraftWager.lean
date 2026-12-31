module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Challenge.DraftLot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FireSupport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# The bid law

Post at any live quote: pore entries are in the drawer by
fee-cover and lift-entry support. The annual draft wins here
on the mask when bills match. The pair shot indeed records
its annual signal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

namespace Challenge

variable {I D : Type} {M : Machine I} {t : Term I D} {c : Challenge M t}
variable {i : I} {r : Region M}
variable {X : I → Tokens} {g : c.Quote}

private theorem backs_fire_wl {p q} {f : MX M p q} {m}
    (h : backs r f i m) (v) :
    (M.bench i).s.Supports (r i) ((f.wl v).fire i m) := by
  refine M.supports_fire _ _ ?_
  rintro ⟨u,k⟩ ⟨z,l⟩
  rw [MX.wl_val]
  have a := Guard.coherent_ofRegion (i := i) r
  by_cases e : u = z
  · subst z
    rw [Mat.wl_same]
    exact Guard.accepts_regrade (a.whisk (h k l) _) _
  · rw [Mat.wl_ne _ _ _ _ e]; exact a.zero ..

theorem Quote.Live.posted (h : g.Live r X i) :
    (g.bill i).Posted (r i) (X i) (g.v.mask i) :=
  ⟨h.bank,h.furnished,h.fresh,h.high,
    fun j => Chart.drawer _ _ h.furnished.toGood h.bank (h.port j),
    fun j => Chart.drawer _ _ h.furnished.toGood h.bank (h.low j),
    fun k => backs_fire_wl (h.aim k) _,
    fun k j => backs_fire_wl (h.via j k) _⟩

namespace Offer

variable (o : c.Offer r X)

theorem pair_signal (d : Disjoint (X i) (t.text i)) (m) :
    (toPair o.pulse).fire i m = (o.draft i m).signal d := by
  have hb : Subsingleton (layer M t X i).idx := inferInstanceAs (Subsingleton (Unit × Unit))
  have e := deg_union d
  refine (M.berth i (p := layer M t X i) ((),()) _ e (tLUnit _).symm
    (o.pulse i m) ((toPair o.pulse).val i m) ?_).trans ?_
  · have l := e.trans (sub_zero _).symm
    unfold toPair MX.val Mat.at
    dsimp only [together]
    exact dite_eq_left l
  · change _ ≫ₐ ((_ ≫ₐ _) ≫ₐ _) = _
    erw [Mor.seq_assoc]
    rfl

theorem awarded_wins (d : Disjoint (X i) (t.text i))
    (h : (o.draft i (g.v.mask i)).Awarded (g.v.mask i) (g.bill i)) :
    o.Wins g i := by
  refine ⟨h.paid,h.loss.le,?_,h.carry,fun k => ?_⟩
  · rw [Viewer.map,MX.glow,o.pair_signal d]
    exact h.signal d
  · simp only [Viewer.map, MX.glow, Offer.change, MX.fire_sub, MX.fire_sum, MX.fire_seq,
      o.pair_signal d]
    exact h.residual d k

end Offer

theorem Maker.forms.good {a : c.Maker} (k : a.forms) : a.Good where
  backed r X f :=
    ⟨fun i m => (k i _ _ m (f i m)).1.backs,
      fun j i m => (k i _ _ m (f i m)).1.carries j⟩
  wins r X f g i h e := by
    refine Offer.awarded_wins _ h.fresh ?_
    change (a i _ _ _ _).Awarded _ _
    rw [← e]
    exact (k ..).2 h.posted

end Challenge

theorem draftLaw : BidLaw where
  maker c := by
    obtain ⟨a,k⟩ := Challenge.Maker.exists_forms (c := c)
    exact ⟨a,k.good⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
