module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Register
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Fill
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Covering by packets implies rank comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac Reg

private lemma sweep {L M N : Type*}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M]
    [CompleteLattice N] [Ranked N] [CutOK N]
    (P : IndepPair L M N) {ι} [Fintype ι] {x : ι → L}
    (h : Covers ⊤ x) (z : N) (θ : ℝ)
    (k : ∀ i, ∃ y, θ ≤ rk y ∧ P.rect (x i) y ≤ z) :
    θ * rk (⊤ : L) ≤ rk z := by
  classical
  rw [← top_inf_eq z, ← map_top P.left, ← covers_top.mp h]
  clear h
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    obtain ⟨y, hy, hr⟩ := k i
    rw [Finset.sup_insert]
    let a := s.sup x
    let b := x i
    have h₁ : P.rect b y ⊔ (P.left a ⊓ z) ≤ P.left (b ⊔ a) ⊓ z := by
      rw [map_sup]
      exact le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le hr inf_le_right)
    have h₂ : P.rect b y ⊓ (P.left a ⊓ z) ≤ P.rect (b ⊓ a) y := by
      rw [← inf_top_eq y, ← P.rect_inf_rect, P.rect_top]
      exact inf_le_inf (by simp) inf_le_left
    have u := rk_mono h₁
    have v := rk_mono h₂
    rw [P.rk_rect] at v
    have e := rk_sup_add_rk_inf (P.rect b y) (P.left a ⊓ z)
    rw [P.rk_rect] at e
    have g := mul_le_mul_of_nonneg_right hy
      (sub_nonneg.mpr (rk_mono (inf_le_left (a := b) (b := a))))
    linear_combination u + v - e + ih + g + θ * (rk_sup_add_rk_inf b a)

variable {R : Arith}

lemma mosaic [Coherent R] {A X : Reg R} [NeutralTensor R]
    {ι : Type} [Finite ι] {x : ι → A.Cut}
    (h : Covers ⊤ x) (z : (A ⊗ᵣ X).Cut) (θ : ℝ)
    (k : ∀ i, ∃ y : X.Cut, θ ≤ nrk y ∧ (x i).tensor y ≤ z) : θ ≤ nrk z := by
  let := Fintype.ofFinite ι
  rw [nrk, show rk (⊤ : (A ⊗ᵣ X).Cut) = (A ⊗ᵣ X).b.rank from Sb.rk_top _,
    le_div_iff₀ (Reg.pos _), Reg.rank_tensor, mul_comm A.b.rank,
    ← mul_assoc]
  have top : rk (⊤ : A.Cut) = A.b.rank := Sb.rk_top _
  rw [← top]
  refine sweep (Sb.pair ..) h z _ fun i => ?_
  obtain ⟨y,hy,hz⟩ := k i
  rw [nrk, show rk (⊤ : X.Cut) = X.b.rank from Sb.rk_top _, le_div_iff₀ X.pos] at hy
  exact ⟨y,hy,by rw [Sb.rect_eq_tensor]; exact hz⟩

lemma columns_cover {d : ℕ} {E : Fin d → R.Bundle}
    {ι : Type} [Finite ι] {x : ∀ j, ι → (E j).Cut}
    (h : ∀ j, Covers ⊤ (x j)) :
    Covers (⊤ : (colB E).Cut)
      (fun i : Fin d → ι => colBox fun j => x j (i j)) := by
  induction d with
  | zero =>
    intro z k
    exact k Fin.elim0
  | succ d ih =>
    intro z k
    have u := ih (E := Fin.tail E) (x := Fin.tail x) (fun j => h j.succ)
    refine (h 0).tensor u z ?_
    rintro ⟨a,i⟩
    exact k (Fin.cons a i)
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
