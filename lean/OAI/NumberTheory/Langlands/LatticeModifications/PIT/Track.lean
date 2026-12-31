module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Mobile
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff.TariffFoot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FeeSample

/-!
Movement of prices along credit insertion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track

open Tariff Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I}
    {p : Lamps M} {k : Kite.Provider M} {m : I → Marker}
    {A B Y X : I → Tokens} {x y : Qty} {r t : ∀ i, Slip M i}

structure Pass (s : Station I) (m : I → Marker) (A B : I → Tokens)
    (f : Coins M Y) : Prop where
  credit : Credit s f
  fits : Fits s A m Y
  adds : ∀ᶠ i in s.U.f, A i ∪ Y i = B i

abbrev insertMap (p : Lamps M) (A B : I → Tokens) (f : Coins M Y) :=
  fun i => (p i).eye.map (put M i (A i) (Y i) (B i) (f i))

variable {f : Coins M Y}

theorem Pass.gains (e : Pass s m A B f) :
    ∀ᶠ i in s.U.f, deg (A i) + deg (Y i) = deg (B i) := by
  filter_upwards [e.fits.disj,e.adds] with i d b
  rw [← deg_union d,b]

theorem Pass.mobile (e : Pass s m A B f) (w : Anchor s p k)
    {P : Plate p} (a : Site s x A m) (b : Site s x B m)
    (g : Protected s k x P) (v : Auth s A r) (u : Auth s B t) :
    (stampGauge s p m).Mobile (insertMap p A B f) (note P A r) (note P B t) := by
  refine ⟨(w.clears _ e.credit).mark a.toMark e.fits e.adds,
    fee_push a b g.tight w.full f e.gains v u,?_⟩
  have h : Auth s (addenda A Y) t := by
    filter_upwards [u,e.adds] with i good q
    rwa [← q] at good
  have cmp := g.covers _ e.credit _ _ a.toMark a.use.spare e.fits _ _ v h
  change Ble s p m _ _
  unfold insertMap note
  refine Tendsto.congr' ?_ cmp
  filter_upwards [e.adds] with i q
  rw [← q]

abbrev coins (r : ∀ i, Slip M i) :
    Coins M (fun i => (r i).rest) :=
  fun i => (r i).fee

theorem fromBase (a : Site s x A m) (e : Auth s A r) :
    Pass s m (Tariff.base r) A (coins r) :=
  ⟨e.credit a.allowed a.use.spare,e.fits a.toMark,e.join⟩

private theorem rest_sub (e : Auth s A r) :
    ∀ᶠ i in s.U.f, (r i).rest ⊆ A i := by
  filter_upwards [e] with i v
  rw [v.rest]
  exact Finset.sdiff_subset

theorem along (a : Site s x A m) (e : Auth s A r) (h : Fits s A m X) :
    Pass s m (addenda (Tariff.base r) X) (addenda A X) (coins r) where
  credit := (fromBase a e).credit
  fits := by
    have f := (fromBase a e).fits
    refine ⟨?_,f.before⟩
    filter_upwards [f.disj,h.disj,rest_sub e] with i p q k
    exact Finset.disjoint_union_left.mpr ⟨p,q.symm.mono_right k⟩
  adds := by
    filter_upwards [e.join] with i p
    unfold addenda Tariff.base
    rw [Finset.union_right_comm,p]

theorem after (a : Extra s y X) (e : Auth s X r) (h : Fits s A m X) :
    Pass s m (addenda A (Tariff.base r)) (addenda A X) (coins r) where
  credit := e.credit a.allowed a.use.spare
  fits := by
    have q := fits_right h (rest_sub e)
    refine ⟨?_,q.before⟩
    filter_upwards [q.disj,e] with i d g
    refine Finset.disjoint_union_left.mpr ⟨d,?_⟩
    rw [g.rest]
    exact Finset.disjoint_sdiff
  adds := by
    filter_upwards [e.join] with i p
    unfold addenda Tariff.base
    rw [Finset.union_assoc,p]

end Track

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
