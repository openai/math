module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.ChernTransfer


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

variable {k R S : Type} [Field k] [Field R] [Field S]
variable {H : Coh.{u} k R} {K : Coh.{v} k S}
variable {d : K.C1} {t : K.Trace}

/-- Has the standard structural theory of cycle classes for each
Tate generator, with the class of each cycle specifying a definite
tensor (linear map from a tensor power of the Tate line). -/
structure Good (H : Coh.{u} k R) : Prop where
  exists_ne_zero : ∃ h : H.g (line k) 2, h ≠ 0
  gen {h : H.g (line k) 2} (hh : h ≠ 0) : H.gen (H.c1Of h) = h
  strong {h : H.g (line k) 2} (hh : h ≠ 0) :
    H.Strong (H.c1Of h) (H.canonicalTrace (H.c1Of h))
  cycle_smul {h : H.g (line k) 2} (hh : h ≠ 0)
      {a : R} (na : a ≠ 0) {X} (hx : SP X) (r : ℕ) (Z : X.Cycles r) :
    H.cycle (H.c1Of (a • h)) X r Z = a^r • H.cycle (H.c1Of h) X r Z

lemma Good.basis (g : H.Good) {h : H.g (line k) 2} (hh : h ≠ 0) :
    Bijective (fun a : R => a • h) := by
  have G := g.strong hh
  rw [← g.gen hh]
  exact G.toBundleFormula.gen_basis G.toTheory.base

variable [IsAlgClosed k] [CharZero R] [CharZero S]

lemma Ext.good [IsAlgClosed S] [ScalarThm.{u,v}] [CompareChern.{u,v}]
    {σ : R →+* S} (e : H.Ext K σ SP) (g : K.Strong d t) :
    H.Good where
  exists_ne_zero := e.exists_ne_zero g.toBundleFormula g.toTheory.base
  gen hh := e.gen_c1Of g.toBundleFormula g.toTheory.base hh
  strong hh := e.strong_c1Of g hh
  cycle_smul hh _ na _ hx := e.cycle_smul g.toBundleFormula g.toTheory.base hh na hx

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
