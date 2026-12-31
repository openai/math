module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.WindowAward
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.WindowLower
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Pannier

/-! Convert window race to FG race, and conversely in the upper case. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands

open Ordinary Filter
open scoped Ac

private lemma scale {d : ℝ} (hd : 0 < d) {p q x y : ℝ} :
    p * (d*x) ≤ q * (d*y) ↔ p*x ≤ q*y := by
  rw [mul_left_comm, mul_left_comm q, mul_le_mul_iff_right₀ hd]

variable [GenericKit.{0}]
variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] {X : I → Type}
variable (c : Capsule C X) (U : UFrame I) (t : ℕ → ∀ i, X i → Prop) (r : ℝ) (d : I → ℝ)

abbrev WinUpper :=
  Ordinary.Upper U (fun i => d i * c.mass i) (fun i => d i * c.unit i) r (c.pages t d)

variable {c U t r d}

lemma win_upper (h : Upper U c.mass c.unit r (c.inbox t)) (hd : ∀ i, 0 < d i) :
    c.WinUpper U t r d := by
  intro n B b ε e
  filter_upwards [h n B b ε e] with i hi N R hR l
  choose x m eq using hR
  have h := hi N x m ((scale (hd i)).mp l)
  rw [← show (fun j => genRed _ (x j)) = R from funext eq,mul_left_comm]
  exact (_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.rk_sup_genRed_le _ _ (hd i).le).trans
    (mul_le_mul_of_nonneg_left h (hd i).le)

lemma upper_of_win (h : ∀ d, (∀ i, 1 ≤ d i) → c.WinUpper U t r d) :
    Upper U c.mass c.unit r (c.inbox t) := by
  apply upper_width
  intro n B b ε e l d hl hd
  filter_upwards [h d hd n B b ε e,hl] with i hi m
  have hp := lt_of_lt_of_le zero_lt_one (hd i)
  rw [(l i).bid_max,div_le_iff₀ hp,mul_comm _ (d i),mul_left_comm]
  exact hi _ _ (fun j => ⟨_,⟨_,m.1 j,rfl⟩,rfl⟩) ((scale hp).mpr m.2)

lemma WinLower.lower (h : c.WinLower U t r d) (hd : ∀ i, 0 < d i) :
    Lower U c.mass c.unit r (c.inbox t) := by
  intro ε e
  obtain ⟨n,B,b,h⟩ := h ε e
  refine ⟨n,B,b,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨N,R,hR,l,k⟩ := hi
  choose x m eq using hR
  refine ⟨N,x,m,(scale (hd i)).mp l,?_⟩
  rw [← show (fun j => genRed _ (x j)) = R from funext eq,mul_left_comm] at k
  exact le_of_mul_le_mul_left (k.trans (_root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.rk_sup_genRed_le _ _ (hd i).le)) (hd i)

lemma WindowLower.win_mono {s} (h : c.WindowLower U t r) (le : t ≤ s)
    (hd : ∀ i, 1 ≤ d i) :
    c.WinLower U s r d := by
  intro ε e
  obtain ⟨n,B,h⟩ := h ε e
  refine ⟨n,max 1 B,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [h] with i hi
  obtain ⟨N,x,m,l,k⟩ := hi
  refine ⟨N,_,(fun j => ⟨_,⟨_,le _ _ _ (m j),rfl⟩,rfl⟩),?_,k _ (hd i)⟩
  exact (scale (zero_lt_one.trans_le (hd i))).mpr
    (l.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (c.unit_pos i).le))

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
