module

public import OAI.NumberTheory.RankCircuits.Assembly.Capped
public import OAI.NumberTheory.RankCircuits.Cash.Field

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

variable {g : Scale} {x y : g.R} {a b : ℝ}

namespace Capped

open St

lemma tiny (h : x ≺ 1) : Capped x 0 := zero.down (by trop)

lemma two : Capped (2:g.R) 2 := st (HasSt.ofNat 2)
lemma one : Capped (1:g.R) 1 := st .one

/-- Settle two residual goals, in g.R then ℝ. -/
lemma settle (h : Capped x a) (k : y ≤ₐ[2] x) (l : a ≤ b) : Capped y b :=
  (h.down k).mono l

lemma twice (h : Capped x a) : Capped (2*x) (2*a) :=
  h.mul (HasSt.ofNat 2) (by norm_num)

lemma left (h : Capped x a) (hb : 0 ≤ b) : Capped (g.ofReal b*x) (b*a) := h.scale hb

lemma both (h : Capped x a) (k : Capped y b)
    (xy : 0 ≤ x ∧ 0 ≤ y := by first | constructor <;> cash | trop) :
    Capped (x*y) (a*b) := by
  have p := has_sts (by trop : x ≼ 1)
  apply (k.mul p xy.1).mono
  gcongr
  · exact (k.down (.of_le xy.2)).nonneg
  · exact h.back p

lemma square (h : Capped x a) (hx : 0 ≤ x := by cash) : Capped (x^2) (a^2) := by
  rw [sq,sq]; exact h.both h

lemma root (hp : 0 ≤ a) (h : Capped (x^2) (a^2)) : Capped x a := by
  have p := has_sts (by trop : x ≼ 1)
  exact (st p).mono (by cash [h.back (p.pow 2)])

lemma closed (h : ∀ e : ℝ, 0 < e → Capped x (a+e)) : Capped x a := by
  rcases le_total x (g.ofReal a) with l|l
  · exact AlmostLE.of_le l
  have p := has_sts (by trop [h 1 zero_lt_one] : x ≼ 1)
  exact (st p).mono (le_of_forall_pos_le_add (fun e he => (h e he).back p))

/-- Renormalized cost comparison at a moderate scale. -/
lemma refineScale {s t : g.R} (ht : 0 < t) (u : t⁻¹ ≼ₐ[s] 1)
    (h : Capped (x/t) a) (k : y ≤ₐ[s] x) : Capped (y/t) a := by
  apply h.down
  rw [div_eq_inv_mul,div_eq_inv_mul]
  have := k.mul_left_nonneg (inv_pos.mpr ht).le u
  trop
