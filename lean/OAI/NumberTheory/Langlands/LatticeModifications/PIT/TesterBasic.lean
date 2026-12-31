module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard.Safety
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock

/-!
# Basic requirements for operating an edict

Stock, guard closure, banks, syndetic role reserves (also in complement),
and valid heading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I D ι : Type} {M : Machine I}

def BankZone (U : UFrame I) (b : Region M) :=
  ∀ᶠ i in U.f, (M.bench i).S.Bank (b i)

def ThinZone (U : UFrame I) (b : Region M) :=
  ∀ᶠ i in U.f, (M.bench i).S.Tiny (b i)

structure Wharf.Basic (w : Wharf M) : Prop where
  stock : WellStocked w.st.U w.st.K w.st.F
  guard : ∀ᶠ i in w.st.U.f, w.guard.Coherent i ∧ w.guard.SafeRank i
  bank : BankZone w.st.U w.region
  roles : ManyRoles w.st.U w.roles
  exterior_bank : BankZone w.st.U (fun i => (w.region i)ᶜ)
  exterior_roles : ManyRoles w.st.U (fun i => (w.roles i)ᶜ)

structure Edict.Basic [AddCommGroup D] (e : Edict M D ι) : Prop extends e.toWharf.Basic where
  heading : e.head.Valid e.st.F

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
