module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Take

/-!
# Deferring a venue

We often book a single venue to realize prices along a given face.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

variable {ι κ : Type} {M : Lab κ} (A : Venue M) (L : Lab ι) (p : Route ι κ)

/-- Catalog for a single recipient venue. -/
abbrev deferCat := (Catalog.single UFrame.omega A).along L p

/-- Booking along a face, called deferral because of its use for pulling
charges. -/
abbrev defer := (A.deferCat L p).book

/-- Deferring a charge. -/
def late (q : A.C.Obj → ℂ) : (A.defer L p).C.Obj → ℂ :=
  (A.deferCat L p).bup.take fun _ => q

variable {A L p} {d : ℕ}

theorem stock_deferCat [Finite ι] [Finite κ] (a : A.P.Bench d) (s : p.Safe L M) :
    (A.deferCat L p).Stock d where
  ci := inferInstance
  finite := inferInstance
  lot := Filter.Eventually.of_forall fun _ => ⟨‹Finite κ›, a, s, one_pos⟩

variable {q : A.C.Obj → ℂ}

theorem Funds.defer {z k} (h : A.Funds (p z) k q) :
    (A.deferCat L p).Paid z k (fun _ => q) := by
  refine Filter.Eventually.of_forall fun _ X => ?_
  change ‖q X‖ ≤ k * ((1 : ℝ) • A.P.fare (p z) X).m
  simpa only [one_smul] using h X

theorem Through.defer (h : A.Through (p L.base) q) :
    (A.deferCat L p).Cash (fun _ => q) :=
  ⟨Filter.Eventually.of_forall fun _ => h.isCharge, h.bound.imp fun _ b => b.defer⟩

namespace Through

variable [BookLaw] (h : A.Through (p L.base) q) (a : (A.deferCat L p).Stock d)
include h a

theorem late_through : (A.defer L p).Through L.base (A.late L p q) :=
  h.defer.take_through a.inPrint

theorem late_funds {z} (hz : z ∈ L.ctube) {k} (b : A.Funds (p z) k q) :
    (A.defer L p).Funds z k (A.late L p q) :=
  h.defer.take_funds a.inPrint hz b.defer

end Through

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
