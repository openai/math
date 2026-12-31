module

public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Assembly
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
public import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.BUP.Eventually

/-!
# Sending uniformly controlled arrows

The ordinary bounded-ultraproduct map on Venue families, with uniform toll.
Recipe for Travel.UP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG CategoryTheory Filter

namespace Lab.Catalog

variable {I : Type} {U : UFrame I}
  {ι κ η : Type} {L : Lab ι} {M : Lab κ} {N : Lab η}

/-- Well-stocked families, and a uniform toll. -/
structure Cheap (U : UFrame I) (A : I → Venue L) (B : I → Venue M)
    (f : ∀ i, (A i).C ⟶ (B i).C) : Prop where
  src : ∃ d, (family U A).Stock d
  tgt : ∃ d, (family U B).Stock d
  bound : ∃ c, ∀ᶠ i in U.f, (f i).Toll ((A i).P.price L.base) ((B i).P.price M.base) c

namespace Cheap

variable {A : I → Venue L} {B : I → Venue M} {C : I → Venue N}
  {f f' : ∀ i, (A i).C ⟶ (B i).C} {g : ∀ i, (B i).C ⟶ (C i).C}

theorem trans (h : Cheap U A B f) (k : Cheap U B C g) :
    Cheap U A C (fun i => f i ≫ g i) := by
  obtain ⟨a,ha⟩ := h.bound
  obtain ⟨b,hb⟩ := k.bound
  exact ⟨h.src,k.tgt,a+b,(ha.and hb).mono fun _ t => t.1.trans t.2⟩

theorem congr (h : Cheap U A B f) (e : ∀ᶠ i in U.f, f i = f' i) :
    Cheap U A B f' := by
  obtain ⟨a,ha⟩ := h.bound
  refine ⟨h.src,h.tgt,a,?_⟩
  filter_upwards [e,ha] with i e t
  rwa [← e]

variable [Price.InitialAPI] [BookLaw]

theorem via (h : Cheap U A B f) :
    (family U A).bup.Via (family U B).bup id f
      ((family U A).bup.send (family U B).bup id f) := by
  obtain ⟨_,a⟩ := h.src
  obtain ⟨_,b⟩ := h.tgt
  obtain ⟨_,ha⟩ := h.bound
  apply BUP.Admits.via _ a.inPrint.valid b.inPrint.valid
  exact (a.inPrint.family_matches L.base_mem).admits
    (b.inPrint.family_matches M.base_mem) tendsto_id (DSeries.moves_of_toll ha)

theorem uniq (h : Cheap U A B f) {F}
    (v : (family U A).bup.Via (family U B).bup id f' F)
    (e : ∀ᶠ i in U.f, f i = f' i) :
    (family U A).bup.send (family U B).bup id f = F := by
  obtain ⟨_,a⟩ := h.src
  obtain ⟨_,b⟩ := h.tgt
  exact h.via.of_eventually v a.inPrint.valid b.inPrint.valid b.inPrint.thin e

end Cheap
end Lab.Catalog

namespace Travel

open Supply Lab

variable {σ : Face → Type} {L : ∀ F, Lab (σ F)} {K : Type} {N : K → Type*}

/-- Priced tram. -/
structure Cabin (L : ∀ F, Lab (σ F)) (N : Type*) where
  hall (F) : N → Venue (L F)
  enter (F G) (m) : (hall F m).C ⟶ (hall G m).C
  incl (F) (m n) : (hall F m).C ⟶ (hall F n).C

abbrev Cabin.tram {N : Type*} (x : Cabin L N) : Tram N DGCat.{0} where
  obj F m := (x.hall F m).C
  enter := x.enter
  incl := x.incl

variable (U : UFrame K) (x : ∀ k, Cabin L (N k))

abbrev cabins (F) (m : ∀ k, N k) : Catalog U (L F) :=
  Catalog.family U fun k => (x k).hall F (m k)

def cabinUP : UP U (fun k => (x k).tram) where
  obj F m := (cabins U x F m).book.C
  Cheap {F m G n} := Catalog.Cheap U (fun k => (x k).hall F (m k)) (fun k => (x k).hall G (n k))
  map {F m G n} := (cabins U x F m).bup.send (cabins U x G n).bup id

open Lab.Catalog in
theorem cabin_valid [Price.InitialAPI] [BookLaw] : (cabinUP U x).Valid where
  congr h e := ⟨Cheap.congr h e, Cheap.uniq h (Cheap.via (Cheap.congr h e)) e⟩
  comp h k :=
    have t := Cheap.trans h k
    ⟨t, (t.uniq ((Cheap.via h).trans (Cheap.via k)) (.of_forall fun _ => rfl)).symm⟩
  id _ h e := Cheap.uniq h (.id _) e

end Travel
end OAI.NumberTheory.Langlands.LatticeModifications
