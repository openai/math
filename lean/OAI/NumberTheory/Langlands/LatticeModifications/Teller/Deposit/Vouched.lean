module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Voucher

/-!
# Deposit vouchers register with the caller
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LatticeModifications.Teller.Deposit

open PIT Supply Wall Sleeve

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    (w : Wharf M) {v : Viewer M} {Q : Counter S w.st.F}
    (D : Deposit w.st v Q) (h : w.st.F → ℚ)
    {n : ℕ}
    {Ym : Fin n → I → Tokens} {G : Battery M}

lemma voucher {x a} {f : ∀ j, StepOp (Ym j) G}
    (k : Voucher w.st D.teller.schedule x a f) :
    Voucher w.st (D.caller w h).schedule x a f := by
  obtain ⟨set, dim, _, live, st, acts⟩ := k
  refine ⟨set, dim, live, fun j => (st j).steps.mono fun _ r t ht _ g => ?_, acts⟩
  obtain ⟨_,e⟩ := r t ht
  cases e.symm.trans g

