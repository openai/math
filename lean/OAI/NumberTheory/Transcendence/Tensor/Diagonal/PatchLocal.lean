module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Local rules and open partition functions

A rule per vertex and port matching by the map specify a summation.
Each vertex chooses one of finitely many states, which determines
its weight in the product, as well as its messages. Across each edge
the two message pairs must match, in opposite order.

An open map has certain designated stubs called legs. Its partition
function depends on the messages there. On stubs not designated, the
message must match itself.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Single-vertex rule. -/
structure LocalRule where
  state : Type
  [finite : Finite state]
  msg : state → Port → ℕ × ℕ
  wt : state → ℤ

attribute [instance] LocalRule.finite

/-- States encodable in `w` bits, payloads of at most `w` bits in each
direction, weights in {-1,0,1}. -/
structure LocalRule.Small (r : LocalRule) (w : ℕ) : Prop where
  card : Nat.card r.state ≤ 2^w
  fst (s : r.state) (p : Port) : (r.msg s p).1 < 2^w
  snd (s : r.state) (p : Port) : (r.msg s p).2 < 2^w
  wt (s : r.state) : |r.wt s| ≤ 1

theorem LocalRule.Small.mono {r : LocalRule} {w w' : ℕ}
    (h : r.Small w) (hw : w ≤ w') : r.Small w' :=
  let hle := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  ⟨h.card.trans hle,
   fun s p => (h.fst s p).trans_le hle, fun s p => (h.snd s p).trans_le hle, h.wt⟩

variable {V I : Type}

def LocalRule.messages (r : V → LocalRule) (s : ∀ v, (r v).state) (d : Dart V) : ℕ × ℕ :=
  (r d.1).msg (s d.1) d.2

theorem LocalRule.card_states [Finite V] {r : V → LocalRule}
    {w : ℕ} (hr : ∀ v, (r v).Small w) :
    Nat.card (∀ v, (r v).state) ≤ 2^(w * Nat.card V) := by
  let := Fintype.ofFinite V
  rw [Nat.card_pi, pow_mul, Nat.card_eq_fintype_card (α := V),
    ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod fun v _ => (hr v).card

theorem LocalRule.abs_prod_wt [Fintype V] {r : V → LocalRule}
    {w : ℕ} (hr : ∀ v, (r v).Small w) (s : ∀ v, (r v).state) :
    |∏ v, (r v).wt (s v)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun v _ => (hr v).wt _)

namespace Map

variable (G : Map V) (r : V → LocalRule) (leg : I → Dart V) (x : I → ℕ × ℕ)

structure Matched (m : Dart V → ℕ × ℕ) : Prop where
  flip (d : Dart V) (hd : d ∉ Set.range leg) : m (G.flip d) = (m d).swap
  leg (i : I) : m (leg i) = x i

open Classical in
/-- Open partition function on a finite map with designated legs. -/
def partition : ℤ :=
  ∑ᶠ s : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r s) then ∏ᶠ v, (r v).wt (s v)
    else 0

open Classical in
theorem partition_eq [Fintype V] [Fintype (∀ v, (r v).state)] :
    G.partition r leg x =
      ∑ s : ∀ v, (r v).state,
        if G.Matched leg x (LocalRule.messages r s) then ∏ v, (r v).wt (s v)
        else 0 := by
  simp only [partition, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]

theorem abs_partition_le [Finite V] {w : ℕ} (hr : ∀ v, (r v).Small w) :
    |G.partition r leg x| ≤ 2^(w * Nat.card V) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  rw [partition_eq]
  calc
    _ ≤ ∑ _s : ∀ v, (r v).state, (1:ℤ) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun s _ => ?_)
      split
      · exact LocalRule.abs_prod_wt hr s
      · simp
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_eq_nat_card]
      exact_mod_cast LocalRule.card_states hr

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
