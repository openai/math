module
public import OAI.NumberTheory.RankCircuits.Place

/-! Vertical finite places in the embedding convention. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits

def VPlace (K : Type) [Field K] (p : Nat.Primes) :=
  Quotient (Setoid.ker fun v : FinEmb K p => fun x => ‖v x‖)

abbrev AllVPlace (K : Type) [Field K] := Σ p : Nat.Primes, VPlace K p

namespace VPlace
variable {K : Type} [Field K] {p : Nat.Primes}

def mk (v : FinEmb K p) : VPlace K p := Quotient.mk _ v

def rep (v : VPlace K p) : FinEmb K p := Quotient.out v

@[simp] theorem mk_rep (v : VPlace K p) : mk v.rep = v := Quotient.out_eq v

theorem mk_eq_mk {v w : FinEmb K p} : mk v = mk w ↔ ∀ x, ‖v x‖ = ‖w x‖ :=
  Quotient.eq.trans funext_iff

def weight (v : VPlace K p) : ℝ :=
  Nat.card {w : FinEmb K p // mk w = v} / (Nat.card (FinEmb K p) : ℝ)

variable [NumberField K]

instance : Nonempty (VPlace K p) := Nonempty.map mk inferInstance
instance : Fintype (VPlace K p) := by
  classical
  exact Fintype.ofInjective rep (Function.LeftInverse.injective mk_rep)

theorem weight_pos (v : VPlace K p) : 0 < v.weight := by
  have : Nonempty {w : FinEmb K p // mk w = v} := ⟨⟨_, mk_rep v⟩⟩
  unfold weight
  exact div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)

theorem sum_weight_mul (f : VPlace K p → ℝ) :
    ∑ v, v.weight * f v = (∑ w : FinEmb K p, f (mk w)) / Fintype.card (FinEmb K p) := by
  classical
  rw [← Fintype.sum_fiberwise mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e (w : {w : FinEmb K p // mk w = v}) : mk w.1 = v := w.property
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    weight, Nat.card_eq_fintype_card]
  ring

theorem sum_weight : ∑ v : VPlace K p, v.weight = 1 := by
  have : (Fintype.card (FinEmb K p) : ℝ) ≠ 0 := by positivity
  simpa [this] using sum_weight_mul (fun _ : VPlace K p => 1)

end VPlace
end OAI.NumberTheory.ShaFiniteness
