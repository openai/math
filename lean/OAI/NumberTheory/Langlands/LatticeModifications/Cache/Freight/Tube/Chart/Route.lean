module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Escrow
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route

/-! Earn against asynchronous recipe via germ paths at annual ticks. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

namespace Tube

variable (a : Tube l H M)

structure Chart where
  E : T → (p q : Batch M.N) →
    Mor (meal a.U a.lamps p) (meal a.U a.lamps q) → Prop
  P : T → Batch M.N → Prop

namespace Chart
variable {a} (c : a.Chart)

structure Arc (t : T) {p q} (f : Tape M p q) : Prop where
  left : c.P t p
  right : c.P t q
  paid : (mealMap a.U a.lamps f).IsIso
  edge : c.E t p q (mealMap a.U a.lamps f)

abbrev routes (t : T) :=
  Tide.Route (meal a.U a.lamps) (c.E t) (c.P t)

abbrev manifest : a.Manifest where
  allows f := ∀ᶠ t in l, c.Arc t (f t)
  iso f h := a.send_iso f (h.mono fun _ h => h.paid)

variable {p q : Parcel T M} {i : a.obj p ≅ a.obj q}

theorem tick (h : c.manifest.Path i) :
    ∀ᶠ t in l, ∃ j, c.routes t (p t) (q t) j ∧
      rep i.hom t = a.via.map j.hom := by
  induction h with
  | atom f hf i e =>
    change ∀ᶠ t in l, c.Arc t (f t) at hf
    rw [← e]
    filter_upwards [hf, (a.track_send f).eventually] with t h e
    exact ⟨h.paid.iso, .edge h.left h.right h.edge, e⟩
  | @symm _ _ i _ ih =>
    have h := ((track_rep i.hom).comp (track_rep i.inv)).eq (.id _)
    filter_upwards [ih, h.mp i.hom_inv_id] with t ⟨j,w,e⟩ f
    refine ⟨j.symm, w.symm, ?_⟩
    rw [e] at f
    apply (a.via.iso j).hom_isIso.cancel_left.mp
    exact f.trans (a.via.iso j).hom_inv.symm
  | @trans _ _ _ i j _ _ hi hj =>
    filter_upwards [hi, hj, ((track_rep i.hom).comp (track_rep j.hom)).eventually]
      with t ⟨u,w,e⟩ ⟨v,y,k⟩ h
    refine ⟨u.trans v, w.trans y, h.trans ?_⟩
    rw [e,k]
    exact (a.via.map_seq u.hom v.hom).symm

theorem earn (h : c.manifest.Path i) (ex : a.via.Exact)
    (r : Recipe a.U a.lamps Z) (cost : T → Qty)
    (f : ∀ᶠ t in l, ∀ j, c.routes t (p t) (q t) j → ∀ z,
      j.hom.push (r.k (cost t) (p t) z) = r.k (cost t) (q t) z) :
    Earn (a.collateral r cost p) (a.collateral r cost q) i := by
  filter_upwards [c.tick h, f] with t ⟨j,w,e⟩ k
  intro z
  rw [e]
  exact (ex.sub_push ..).symm.trans (congrArg _ (k j w z))

