module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Hom.Defs

import Mathlib.Order.Zorn
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Additive separation

Simple Hahn lemma for additive bounds.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

variable {E : Type*} [AddCommGroup E]

structure Valid (R : E → ℝ → Prop) : Prop where
  zero : R 0 0
  add {x y b c} : R x b → R y c → R (x+y) (b+c)
  pos {c} : R 0 c → 0 ≤ c

variable {R : E → ℝ → Prop}

lemma Valid.nsmul (v : Valid R) {x b} (h : R x b) (n : ℕ) : R (n • x) (n • b) := by
  induction n with
  | zero => simpa using v.zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact v.add ih h

lemma Valid.max (v : Valid R) : ∃ S, R ≤ S ∧ Maximal Valid S := by
  apply zorn_le_nonempty₀ {R | @Valid E _ R} _ R v
  intro c hc hd a ha
  refine ⟨fun x b => ∃ t ∈ c, t x b,
    show Valid _ from ⟨⟨a,ha,(hc ha).zero⟩, ?_, ?_⟩,
    fun t ht _ _ h => ⟨t,ht,h⟩⟩
  · rintro x y b e ⟨s,hs,h⟩ ⟨t,ht,h'⟩
    obtain ⟨u,hu,su,tu⟩ := hd.directedOn s hs t ht
    exact ⟨u,hu,(hc hu).add (su _ _ h) (tu _ _ h')⟩
  · rintro b ⟨s,hs,h⟩; exact (hc hs).pos h

lemma saturated (m : Maximal Valid R) (x b)
    (h : ∀ (n : ℕ) (c : ℝ), 0 < n → R (-(n • x)) c → -(n • b) ≤ c) :
    R x b := by
  let S := fun y d => ∃ n : ℕ, R (y - n • x) (d - n • b)
  have le : R ≤ S := fun _ _ h => ⟨0, by simpa⟩
  apply m.2 _ le _ _
  · exact ⟨1, by simpa using m.1.zero⟩
  · refine ⟨le _ _ m.1.zero, ?_, ?_⟩
    · rintro y z c d ⟨i,hi⟩ ⟨j,hj⟩
      exact ⟨i+j, by rw [add_smul,add_smul,add_sub_add_comm,
        add_sub_add_comm c]; exact m.1.add hi hj⟩
    · rintro c ⟨n,hn⟩
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · exact m.1.pos (by simpa using hn)
      · rw [zero_sub] at hn
        simpa using (le_sub_iff_add_le.mp (h _ _ hp hn))

def Upper (R : E → ℝ → Prop) (x : E) : Set ℝ :=
  {b | ∃ n : ℕ, 0 < n ∧ R (n • x) (n • b)}

lemma gap (v : Valid R) (x) {b c} (hb : b ∈ Upper R x) (hc : c ∈ Upper R (-x)) :
    -c ≤ b := by
  obtain ⟨i,hi,h⟩ := hb
  obtain ⟨j,hj,k⟩ := hc
  have t := v.add (v.nsmul h j) (v.nsmul k i)
  simp only [← mul_nsmul, Nat.mul_comm j i, smul_neg, add_neg_cancel] at t
  rw [← smul_add] at t
  exact neg_le_iff_add_nonneg.mpr ((nsmul_nonneg_iff (Nat.mul_pos hi hj).ne').mp (v.pos t))

lemma full (m : Maximal Valid R) (x b)
    (h : ∀ c ∈ Upper R (-x), -c ≤ b) : R x b := by
  apply saturated m
  intro n c hn hc
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have := h (c / n) ⟨n,hn,by rw [smul_neg,nsmul_eq_mul,mul_div_cancel₀ _ hn'.ne']; exact hc⟩
  rw [neg_le,nsmul_eq_mul]
  rwa [← neg_div,div_le_iff₀' hn'] at this

public lemma hahn (R : E → ℝ → Prop) (zero : R 0 0)
    (add : ∀ {x y b c}, R x b → R y c → R (x+y) (b+c))
    (pos : ∀ {c}, R 0 c → 0 ≤ c)
    (total : ∀ x, ∃ b, R x b) :
    ∃ f : E →+ ℝ, ∀ x b, R x b → f x ≤ b := by
  obtain ⟨S,le,m⟩ := Valid.max ⟨zero,@add,@pos⟩
  have ne (x) : (Upper S x).Nonempty :=
    (total x).elim (fun b h => ⟨b,1,Nat.zero_lt_one,by simpa using le x b h⟩)
  have bd (x) : BddBelow (Upper S x) := by
    obtain ⟨c,hc⟩ := ne (-x)
    exact ⟨-c,fun _ hb => gap m.1 x hb hc⟩
  let f := fun x => sInf (Upper S x)
  have hi (x) : S x (f x) := full m x _ (fun _ hc =>
    le_csInf (ne _) (fun _ hb => gap m.1 x hb hc))
  have lo (x) : S (-x) (-(f x)) := full m _ _ (by
    rw [neg_neg]; exact fun _ hb => neg_le_neg (csInf_le (bd _) hb))
  have up (x b) (h : S x b) : f x ≤ b := csInf_le (bd _) ⟨1,Nat.zero_lt_one,by simpa⟩
  refine ⟨⟨⟨f,(up _ _ m.1.zero).antisymm (m.1.pos (hi 0))⟩,?_⟩,
    fun x b h => up x b (le _ _ h)⟩
  intro x y
  apply le_antisymm (up _ _ (m.1.add (hi x) (hi y)))
  have t := m.1.add (hi (x+y)) (m.1.add (lo x) (lo y))
  rw [← neg_add,← neg_add,add_neg_cancel,← sub_eq_add_neg] at t
  exact sub_nonneg.mp (m.1.pos t)

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
