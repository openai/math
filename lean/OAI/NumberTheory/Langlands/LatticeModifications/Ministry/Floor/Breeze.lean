module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.SwapKit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating.Tuning

/-!
# Inputs for the pricing theorem, before pricing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}


namespace Floor

omit [Field F] [NumberField F] in
lemma pin_of_stock (w : WellStocked r.U r.K r.F) : ∃ m, Clerk.Pinned r m := by
  obtain ⟨l, h⟩ := w.has_heading
  have g := h.leading
  have d := g.drawer (.const g.1 r.batch) (.const g.1 0)
    (r := fun _ => Set.univ) (.of_forall fun _ => Set.mem_univ _)
  have u := (d.marker g.1).1
  exact ⟨_, .of_forall fun _ => rfl, .of_forall fun _ _ => le_rfl,
    u.toAllowed, u.spare.roleSpare⟩

variable {Q : Floor r h e}

lemma Operating.pin (o : Q.Operating) : ∃ m, Clerk.Pinned r m :=
  pin_of_stock o.aboard.stock

lemma Scaled.pos (a : Q.Scaled) : 0 < Q.W := lt_of_lt_of_le one_pos a.width

lemma Scaled.key (a : Q.Scaled) (i t) : (Clerk.dial Q).key i t = (h i).alpha t := by
  change (h i).alpha ((h i).width * (t / Q.W)) = _
  rw [a.exact_width, mul_div_cancel₀ _ a.pos.ne']

lemma Scaled.strict (a : Q.Scaled) (i) : (Clerk.dial Q).Strict i where
  unit X := by rw [a.key]; exact a.zero i le_rfl X
  add ht hu X := by rw [a.key, a.key, a.key]; exact a.add i ht hu X
  key_W X := by
    have w : (Clerk.dial Q).W = (h i).width := (a.exact_width i).symm
    rw [a.key, w, (a.sleeve i).alpha]
    rfl

lemma Operating.wind [Serre.Available.{0}] [OpenWater] [Clerk.SwapKit]
    (o : Q.Operating) : Clerk.Wind Q where
  retune := o.retune
  swap := Clerk.SwapKit.swap o.aboard o.gates.trim o.pin
  tight _ _ _ := o.aboard.sail.tight
  dial_valid := ⟨o.scaled.pos, .of_forall o.scaled.strict⟩
  pad := o.aboard.pad

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
