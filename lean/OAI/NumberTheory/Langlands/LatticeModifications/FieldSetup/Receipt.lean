module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fax
public import OAI.NumberTheory.Langlands.LatticeModifications.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Price

/-! # Paying for a signature through a split bank

Receipt at one reading is the compatibility condition for geometry
to feed the local meter. Witnessed by a zip matrix satisfying a facsimile
through requested depth and supporting a priced Hasse graph on this
signature; no coherence of witnesses across readings needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Hasse _root_.OAI.NumberTheory.Langlands.Witt BankSpec

variable {F : Type} [Field F] [NumberField F]
    (S : FieldSetup F) {p : Nat.Primes}

abbrev Call (b : ℕ) (k : Option S.clock.Aux) :=
  Sig b (Fintype.card (S.Idx k))

def Receipt (D : ℕ) {b : ℕ} {k : Option S.clock.Aux}
    (depth : ℝ) (bank : S.Bank k (FrameC p)) (sig : S.Call b k) (cost : ℝ) : Prop :=
  ∃ Z : S.Bank k (AinfQ p (Cp p)),
    Facsimile D depth bank ((S.spec k).includeFrame Z) ∧
    let w := (S.rack k).numbered.pair D Z
    w.Margin b ∧ ∃ r : w.Price sig (fun x => -Real.log ‖x‖), r.budget.normal = cost

variable {S} {D b : ℕ} {k : Option S.clock.Aux}
    {v v' : S.Bank k (FrameC p)}
    {d d' c : ℝ} {s : S.Call b k}

lemma Receipt.mono (h : S.Receipt D d v s c) (hd : d' ≤ d) : S.Receipt D d' v s c :=
  let ⟨Z, h, p⟩ := h; ⟨Z, h.mono hd, p⟩

lemma Receipt.of_matches (h : S.Receipt D d v s c) (hm : Matches d v' v) :
    S.Receipt D d v' s c :=
  let ⟨Z, h, p⟩ := h; ⟨Z, h.of_matches hm, p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
