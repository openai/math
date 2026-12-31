module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Sleeve
import OAI.NumberTheory.Langlands.PriceCuts

/-!
AE and composition rules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory

variable {I ι : Type} {L : Lab ι} {U : UFrame I} {V : I → Venue L}
    {x : ∀ i, (V i).C.Obj → ℂ}

variable {y : ∀ i, (V i).C.Obj → ℂ}

open Topology

lemma Solvent.congr (h : Solvent U V x) (e : ∀ᶠ i in U.f, x i = y i) :
    Solvent U V y where
  crew := h.crew
  purse :=
    { eventually := (e.and h.purse.eventually).mono fun _ h => h.1 ▸ h.2
      bound := h.purse.bound.imp fun _ f => (e.and f).mono fun _ h => h.1 ▸ h.2 }

variable [BookLaw]

lemma Solvent.pool_eq (h : Solvent U V x) (e : ∀ᶠ i in U.f, x i = y i) :
    pool U V x = pool U V y := by
  funext X
  obtain ⟨Y, ⟨i⟩⟩ := h.valid.exists_rep X
  have k := h.congr e
  rw [← IsCharge.iso h.charge i, ← IsCharge.iso k.charge i]
  exact tendsto_nhds_unique (h.summable.tendsto h.valid Y) <|
    (k.summable.tendsto h.valid Y).congr' (e.mono fun _ e => congrFun e.symm _)

variable {A B : Venue L}

namespace Sleeve

variable {F : A.C ⟶ (mix U V).C} {p : A.C.Obj → ℂ}
  (h : Sleeve U V F p x)
include h

lemma congr (e : ∀ᶠ i in U.f, x i = y i) : Sleeve U V F p y where
  solvent := h.solvent.congr e
  eq := h.eq.trans (congrArg F.pull (h.solvent.pool_eq e))

lemma pre (G : B.C ⟶ A.C) : Sleeve U V (G ≫ F) (G.pull p) x where
  solvent := h.solvent
  eq := by rw [h.eq]; exact h.solvent.bill_comp rfl

lemma tendsto {X : A.C.Obj} {Y : (Catalog.family U V).bup.pre.Obj}
    (i : F.h.obj X ≅ (Catalog.family U V).bup.ob Y) :
    Tendsto (fun j => x j (Y.1 j)) U.f (𝓝 (p X)) := by
  have e : p X = pool U V x ((Catalog.family U V).bup.ob Y) := by
    rw [h.eq]
    exact IsCharge.iso h.solvent.charge i
  rw [e]
  exact h.solvent.summable.tendsto h.solvent.valid Y

end Sleeve
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
