module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Crew
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Funds on a family
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter
open Catalog (family)

variable {I ι κ : Type} {L : Lab ι} {M : Lab κ}
    (U : UFrame I) (V : I → Venue L)

/-- Uniform charge bounds. -/
structure Purse (z : ι → ℂ) (x : ∀ i, (V i).C.Obj → ℂ) : Prop where
  eventually : ∀ᶠ i in U.f, IsCharge (C := (V i).C.triCat) (x i)
  bound : ∃ k, ∀ᶠ i in U.f, (V i).Funds z k (x i)

variable {U V} {z : ι → ℂ} {x : ∀ i, (V i).C.Obj → ℂ}

theorem paid {k} (h : ∀ᶠ i in U.f, (V i).Funds z k (x i)) :
    (family U V).Paid z k x := by
  filter_upwards [h] with i hi X
  change _ ≤ _ * ((1 : ℝ) • (V i).P.fare z X).m
  rw [one_smul]
  exact hi X

namespace Purse

theorem through (h : Purse U V z x) : ∀ᶠ i in U.f, (V i).Through z (x i) :=
  let ⟨_, b⟩ := h.bound
  (h.eventually.and b).mono fun _ ⟨c,d⟩ => d.through c

theorem cash (h : Purse U V L.base x) : (family U V).Cash x :=
  let ⟨_,b⟩ := h.bound
  ⟨h.eventually, _, paid b⟩

variable [Price.InitialAPI] (v : Crew U V)
include v

theorem inland {p : Route κ ι} {a b} (h : Purse U V (p a) x) (s : p.Safe M L)
    (ha : a ∈ M.ctube) (hb : b ∈ M.tube) : Purse U V (p b) x := by
  obtain ⟨k,hk⟩ := h.bound
  obtain ⟨t, ht, r⟩ := (mem_tube.mp hb).exists_fitsC (a-b)
  have ha := s.maps_closed ha
  refine ⟨h.eventually, max k 0 * Real.exp (6*v.degree*(1+t)), ?_⟩
  filter_upwards [hk,v.bench] with i f g
  apply (f.mono g ha (le_max_left k 0)).cost g
    (s.maps_closed (M.tube_subset_ctube hb)) ha ht.le _ (le_max_right _ _)
  rw [← p.lin_sub]; exact s.fitsC_im r ht.le

variable (h : Purse U V z x) (hz : z ∈ L.ctube)
include h hz

theorem base : Purse U V L.base x :=
  inland v h (Route.enters_id L).toSafe hz L.base_mem

variable [BookLaw]

theorem funds {k} (f : ∀ᶠ i in U.f, (V i).Funds z k (x i)) :
    (mix U V).Funds z k (pool U V x) :=
  (h.base v hz).cash.take_funds v.stock.inPrint hz (paid f)

theorem pool : (mix U V).Through z (pool U V x) :=
  let ⟨_,b⟩ := h.bound
  (h.funds v hz b).through ((h.base v hz).cash.take_isCharge v.stock.inPrint)

end Purse

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
