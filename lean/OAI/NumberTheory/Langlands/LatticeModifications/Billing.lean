module

public import OAI.NumberTheory.Langlands.LatticeModifications.PackFeeAPI.PackFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk
public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.Paying

/-!
# Billing a harness

Assemble fees first along lanes, then across a shelf after rolling
out through D twists. The bill is unchanged. For the standard
harness the result is exactly the sticker.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open CategoryTheory AG Cable
open scoped TensorProduct

namespace Harness

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y}
  {s : BankSpec} {σ : Equiv.Perm s.Wire} [Fintype s.Lane] [Fintype s.Wire]

def bill (h : Harness p G s σ) : ℚ ⊗[ℤ] EPic G :=
  ∑ j, (h.lane j).bill

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]
  [RelPicAPI p k] {h : Harness p G s σ} {m w : ℕ}

lemma Narrow.bill_pull (hh : h.Narrow m) [PerfectLocal p Y] [PerfectLocal p H.arr]
    {f : Y ⟶ X} (u : H.Map G f) :
    (h.pull u).bill = EPic.pullQ u h.bill := by
  rw [bill, bill, map_sum]
  exact Finset.sum_congr rfl fun j _ => Cable.bill_pull (hh j) u

variable [BackAPI p k]

lemma Narrow.bill_place (hh : h.Narrow m)
    {a : _ → Socket p G _ _} {v : ∀ j, Pass (h.socket j) (a j)}
    (hv : ∀ j, (v j).Narrow w) :
    (h.place v).bill = h.bill - ∑ j, (v j).fee := by
  rw [bill, bill, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => Cable.bill_place (hh j) (hv j) one_ne_zero

lemma Narrow.bill_pack (hh : h.Narrow m) [PackFeeAPI p k]
    {D n : ℕ} (hσ : σ ^ D = 1) (r : s.shelf (Fin n)) (hD : D ≠ 0) :
    (h.pack D hσ r).bill = h.bill := by
  rw [Cable.bill, bill, Harness.pack]
  dsimp only
  have hn j := (h.lane j).narrow_roll (hh j) D
  erw [Pass.fee_cast, PackFeeAPI.pack r hn, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => Cable.bill_roll (hh j) hD

end Harness

namespace Wall.Shape

variable {R : Roster} (S : Shape R)
  [PerfectLocal R.p (S.atlas ⊤)] [PerfectLocal R.p (S.gd ⊤).arr]
  [RelPicAPI R.p R.k] [BackAPI R.p R.k] [PanelBillAPI R]
  (i : R.I) {a : Option (S.profile i).Aux}

lemma bill_harness (d : (S.profile i).Desk a) :
    (S.harness i d).bill = EPic.pullQ (S.forgetMap le_top) (S.deskPrice i d) := by
  rw [Harness.bill]
  cases a with
  | none =>
    change (∑ j : Bool, ((S.harness i d).lane j).bill) = _
    rw [Fintype.sum_bool, deskPrice_none, map_add, add_comm]
    exact congrArg₂ (· + ·) (S.bill_vertexCable ..) (S.bill_vertexCable_dual ..)
  | some j =>
    change (∑ l : Unit, ((S.harness i d).lane l).bill) = _
    rw [Fintype.sum_unique, deskPrice_some]
    cases d
    · simp only [Bool.false_eq_true, ↓reduceIte, map_zero]
      exact Cable.bill_one
    · exact S.bill_auxCable_dual i j

end Wall.Shape
end OAI.NumberTheory.Langlands.LatticeModifications
