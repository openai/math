module

public import OAI.NumberTheory.RankCircuits.Trop.Pack

/-!
Certificates witnessing linear dependencies and incompatibility with signs and
relative magnitude. If ∑ aᵢ xᵢ = 0 with a₀x₀ > 0, some aⱼxⱼ is negative
and |x₀| ≼ |xⱼ|. Similarly for mere nonvanishing.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tropic

open OAI.NumberTheory.RankCircuits.Growth

variable (k : Kit)

/-- In signed mode: x has indicated sign (false = nonnegative). Else x vanishes. -/
def Good (signed minus : Bool) (x : k.K) : Prop :=
  cond signed (cond minus (x ≤ 0) (0 ≤ x)) (x = 0)

def Cmp (g x y : k.K) : Prop := x ≼ₐ[g] y

/-- Atom used in linear case splits (signed case). -/
def Promo (minus : Bool) (t x : k.K) : Prop := (t ≼ x) ∧ ¬ Good k true minus x

namespace Lin

variable (b : Basis k)

/-- Certifies an exact linear relation. -/
def Zero (c : Pack) : Prop := Decode b.base b.env c 0

private theorem atSpot {c : Pack} {x : k.K} (h : Spot k b c x) :
    Decode b.base b.env c x := by
  rcases h with ⟨i,rfl,rfl⟩
  exact Decode.spot _

theorem rz (x : k.K) (c : Pack) (h : Spot k b c x) (hx : x = 0) : Zero k b c := by
  subst x; exact atSpot k b h

theorem req (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (e : x = y) : Zero k b (c.plus d.swap) := by
  simpa only [Zero, e, add_neg_cancel] using (atSpot k b hx).plus (atSpot k b hy).swap

theorem radd (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (z : k.K) (f : Pack) (hz : Spot k b f z) (e : x+y = z) :
    Zero k b ((c.plus d).plus f.swap) := by
  simpa only [Zero, e, add_neg_cancel]
    using ((atSpot k b hx).plus (atSpot k b hy)).plus (atSpot k b hz).swap

theorem rscale (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (n m : Nat) (e : n • x = m • y) :
    Zero k b ((c.times n).plus (d.times m).swap) := by
  simpa only [Zero, e, add_neg_cancel]
    using ((atSpot k b hx).times n).plus ((atSpot k b hy).times m).swap

theorem rzNeg (c : Pack) (h : Zero k b c) : Zero k b c.swap := by
  simpa only [Zero, neg_zero] using Decode.swap h

theorem rzTimes (c : Pack) (h : Zero k b c) (n : Nat) : Zero k b (c.times n) := by
  simpa [Zero] using Decode.times h n

theorem rzPlus (c : Pack) (h : Zero k b c) (d : Pack) (g : Zero k b d) :
    Zero k b (c.plus d) := by
  simpa only [Zero, add_zero] using Decode.plus h g

variable (signed : Bool) (t : k.K)

/-- Nonnegative (resp zero), modulo o(t). -/
def Ok (x : k.K) : Prop := Good k signed false x ∨ x ≺ t

def NN (c : Pack) : Prop := ∃ x : k.K, Decode b.base b.env c x ∧ Ok k signed t x

theorem ofZero (c : Pack) (h : Zero k b c) : NN k b signed t c :=
  ⟨0,h,Or.inl (by cases signed <;> simp [Good])⟩

private theorem mixed {x y : k.K} (hx : Good k signed false x) (hy : y ≺ t) :
    Ok k signed t (x+y) := by
  cases signed with
  | false =>
    change x = 0 at hx
    rw [hx, zero_add]
    exact Or.inr hy
  | true =>
    change 0 ≤ x at hx
    rcases le_total 0 (x+y) with h | h
    · exact Or.inl h
    · have : |x+y| ≤ |y| := by
        rw [abs_of_nonpos h]
        exact (neg_le_neg (le_add_of_nonneg_left hx)).trans (neg_le_abs _)
      exact Or.inr ((Grow.of_abs_le this).trans_much hy)

theorem plus (c : Pack) (h : NN k b signed t c) (d : Pack) (g : NN k b signed t d) :
    NN k b signed t (c.plus d) := by
  obtain ⟨x,ex,hx⟩ := h
  obtain ⟨y,ey,hy⟩ := g
  refine ⟨x+y,ex.plus ey,?_⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    cases signed with
    | false =>
      change x = 0 at hx; change y = 0 at hy
      show x+y = 0; rw [hx, hy, add_zero]
    | true => exact add_nonneg hx hy
  · exact mixed k signed t hx hy
  · rw [add_comm]
    exact mixed k signed t hy hx
  · exact Or.inr (hx.add hy)

theorem times (c : Pack) (h : NN k b signed t c) (n : Nat) :
    NN k b signed t (c.times n) := by
  obtain ⟨x,e,hx⟩ := h
  refine ⟨n • x,e.times n,?_⟩
  rcases hx with hx | hx
  · left
    cases signed with
    | false =>
      change x = 0 at hx
      show n • x = 0; simp [hx]
    | true =>
      show 0 ≤ n • x; rw [nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hx
  · exact Or.inr ((Grow.nsmul x n).trans_much hx)

variable (minus : Bool)

private theorem good_iff (x : k.K) :
    Good k signed minus x ↔ Good k signed false (cond minus (-x) x) := by
  cases signed <;> cases minus <;> simp [Good]

private theorem ofSpot (x : k.K) (c : Pack) (h : Spot k b c x) :
    Decode b.base b.env (cond minus c.swap c) (cond minus (-x) x) := by
  cases minus with
  | false => exact atSpot k b h
  | true => exact (atSpot k b h).swap

theorem ofGood (x : k.K) (c : Pack) (h : Spot k b c x) (hx : Good k signed minus x) :
    NN k b signed t (cond minus c.swap c) :=
  ⟨_,ofSpot k b minus x c h,Or.inl ((good_iff k signed minus x).mp hx)⟩

theorem ofSmall (x : k.K) (c : Pack) (h : Spot k b c x) (hx : ¬ Cmp k 2 t x) :
    NN k b signed t (cond minus c.swap c) := by
  have g : cond minus (-x) x ≼ x := Grow.of_abs_le (by cases minus <;> simp)
  exact ⟨_,ofSpot k b minus x c h,Or.inr (g.trans_much hx)⟩

theorem ofNotPromo (x : k.K) (c : Pack) (h : Spot k b c x) (hx : ¬ Promo k minus t x) :
    NN k b true t (cond minus c.swap c) := by
  by_cases g : Good k true minus x
  · exact ofGood k b true t minus x c h g
  · exact ofSmall k b true t minus x c h (fun e => hx ⟨e,g⟩)

private theorem ok_elim (n : Nat) (hx : ¬ Good k signed minus t) :
    ¬ Ok k signed t ((n+1) • cond minus (-t) t) := by
  let x := cond minus (-t) t
  have h : ¬ Good k signed false x := (good_iff k signed minus t).not.mp hx
  have c : (1 : k.K) ≤ ((n+1 : Nat) : k.K) := by simp
  have p := zero_lt_one.trans_le c
  show ¬ Ok k signed t ((n+1) • x)
  rw [nsmul_eq_mul]
  intro g
  rcases g with g | g
  · apply h
    cases signed with
    | false => exact (mul_eq_zero.mp g).resolve_left p.ne'
    | true => exact nonneg_of_mul_nonneg_right g p
  · apply g
    apply Grow.of_abs_le
    have : |t| = |x| := by cases minus <;> simp [x]
    rw [this, abs_mul, abs_of_pos p]
    exact le_mul_of_one_le_left (abs_nonneg x) c

-- Here minus labels the term certified NN (opposite of the target
-- coefficient sign in the conflict equation).
theorem finish (c : Pack) (h : Spot k b c t)
    (d : Pack) (g : NN k b signed t d) (n : Nat)
    (check : Checked k b (d.plus (((cond minus c.swap c).times (n+1)).swap)))
    (hx : ¬ Good k signed minus t) : False := by
  obtain ⟨x,e,good⟩ := g
  have z := (e.plus (((ofSpot k b minus t c h).times (n+1)).swap)).eq_zero check
  rw [← sub_eq_add_neg, sub_eq_zero] at z
  exact ok_elim k signed t minus n hx (z ▸ good)

end Lin
end OAI.NumberTheory.RankCircuits.Tropic
