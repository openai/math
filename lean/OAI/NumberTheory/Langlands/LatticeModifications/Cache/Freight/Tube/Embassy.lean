module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Escrow

/-! Building manifests from tickwise admissible paths -/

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
local notation "F" => meal a.U a.lamps
local notation "FM" => mealMap a.U a.lamps

/-- Tickwise letters of credit. -/
structure Visa where
  allows (t : T) {p q : Batch M.N} : IsoA (F p) (F q) → Prop
  symm (t : T) {p q} (i : IsoA (F p) (F q)) : allows t i → allows t i.symm
  trans (t : T) {p q r} (i : IsoA (F p) (F q)) (j : IsoA (F q) (F r)) :
    allows t i → allows t j → allows t (i.trans j)

variable {a} {p q : Parcel T M}

namespace Visa
variable (v : a.Visa)

/-- Manifest issued by a visa. -/
def manifest : a.Manifest where
  allows {p q} f :=
    ∀ᶠ t in l, ∃ i : IsoA (F (p t)) (F (q t)), v.allows t i ∧ FM (f t) = i.hom
  iso _ h := a.send_iso _ (h.mono fun _ ⟨i, _, e⟩ => e.symm ▸ i.hom_isIso)

theorem realizes {i : a.obj p ≅ a.obj q} (h : v.manifest.Path i) :
    ∀ᶠ t in l, ∃ j : IsoA (F (p t)) (F (q t)),
      v.allows t j ∧ rep i.hom t = a.via.map j.hom ∧ rep i.inv t = a.via.map j.inv := by
  induction h with

  | atom f h i e =>
    have t := a.track_send f
    rw [e] at t
    filter_upwards [t.eventually,h,rep_hom_inv_id i] with t k h r
    obtain ⟨j,u,jf⟩ := h
    rw [jf] at k
    refine ⟨j,u,k,?_⟩
    rw [k] at r
    calc
      _ = a.via.map j.inv ≫ₐ a.via.map j.hom ≫ₐ rep i.inv t :=
        ((a.via.iso j).inv_hom_seq _).symm
      _ = _ := (congrArg _ r).trans (Mor.seq_aid _)
  | symm _ ih =>
    exact ih.mono fun t ⟨j,u,h,k⟩ => ⟨j.symm,v.symm t j u,k,h⟩
  | @trans _ _ _ i j _ _ ih jh =>
    filter_upwards [ih,jh,rep_comp i.hom j.hom,rep_comp j.inv i.inv] with t h k u w
    obtain ⟨x,X,xh,xi⟩ := h
    obtain ⟨y,Y,yh,yi⟩ := k
    rw [xh,yh] at u
    rw [yi,xi] at w
    exact ⟨x.trans y, v.trans t x y X Y,
      u.trans (a.via.map_seq _ _).symm, w.trans (a.via.map_seq _ _).symm⟩

theorem earns (ex : a.via.Exact) (r : Recipe a.U a.lamps Z)
    (c c' : T → Qty) {i : a.obj p ≅ a.obj q} (h : v.manifest.Path i)
    (k : ∀ᶠ t in l, ∀ j : IsoA (F (p t)) (F (q t)), v.allows t j → ∀ z,
      j.hom.push (r.k (c t) (p t) z) = r.k (c' t) (q t) z) :
    Earn (a.collateral r c p) (a.collateral r c' q) i := by
  filter_upwards [v.realizes h,k] with t h k
  obtain ⟨j,u,e,_⟩ := h
  intro z
  rw [e]
  exact (ex.sub_push ..).symm.trans (congrArg _ (k j u z))

