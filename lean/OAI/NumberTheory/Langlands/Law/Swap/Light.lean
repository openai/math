module

public import OAI.NumberTheory.Langlands.Law.Swap.Proto
public import OAI.NumberTheory.Langlands.SeedMarked
import OAI.NumberTheory.Langlands.Law.Swap.Arena
import OAI.NumberTheory.Langlands.Law.Branch.Program

/-! # Lighting the two-sided arena by a selector -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Branch NFlag

variable {A : Ac.{0}} [Abel A] [Measured A]

section
variable {n : ℕ} (j : Fin n)

private abbrev Others (j : Fin n) := {x : Fin n // x ≠ j} → Bool

private def key : Leaves n ≃ Bool × Others j := Equiv.piSplitAt j _

private theorem charge {X : A} {m} (F : NFlag m (Sb (copies (Leaves n) X))) :
    discrepancy F j ≤ 2 * gap (F.group (key j)).gather := by
  apply head_charge
  intro x y b h
  exact @lt_of_le_of_ne _ (flipped j).toPartialOrder _ _
    (prior_flip (@le_of_lt _ (order n).toPreorder _ _ h)
      (show y j ≤ x j from b.symm.le))
    (@ne_of_lt _ (order n).toPreorder _ _ h)

end

private theorem posCopies (I : Type) [Fintype I] [Nonempty I] {X : A}
    (pos : 0 < len A X) : 0 < len A (copies I X) := by
  simp only [copies, Length.apply_bipro, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_pos (by exact_mod_cast (Fintype.card_pos (α := I))) pos

private theorem enough {d C δ g x r : ℝ} (xp : 0 < x)
    (cp : 0 < C) (dp : 0 < δ) (huge : 18 * d * (C * 2) < δ * g)
    (l : g * x ≤ C * (2*r)) :
    18 * d * x < δ * r := by
  rw [← mul_lt_mul_iff_left₀ (show 0 < C*2 by positivity)]
  linarith only [mul_lt_mul_of_pos_right huge xp, mul_le_mul_of_nonneg_left l dp.le]

variable [Tensor A] [TensorMeasured A] [QLinear A] {ι : Type} {H : Bool → A}
  {α : Type} [Fintype α]
  (op : ∀ s, ι → Mor (H s) (H s))

section
variable (g : α → Glyph ι) (code : Glyph ι → α) (decode : Function.RightInverse code g)

private def μ (a b) := (Glyph.mu (g a) (g b)).map code

include decode

private def x (s) : Labeling (code none) (double H s) :=
  ⟨fun a => Glyph.act op s (g a), by rw [decode]; rfl⟩

private theorem from_program (hp : ∀ s, 0 < len A (double H s))
    (ha : Aligned (point op))
    {D : ℕ} {C δ : ℝ} (cp : 0 < C) (dp : 0 < δ)
    {k r m : ℕ} (huge : 18 * D * (C * 2) < δ * gain k)
    {P : A} (pp : 0 < len A P)
    (F : NFlag m (Sb (copies (Line α k r) P)))
    (i : Lane k) (plan : Program D C (code none) (μ g code) i F) :
    (show Kit op from ⟨P,_,m,F⟩).Proto δ := by
  let K : Kit op := ⟨P,_,m,F⟩
  obtain ⟨T,tp,⟨t⟩⟩ := Arena.make K (Row k × Lane k) hp pp
  let X := x op g code decode
  have eval (c : Row k → Bool) : t.Lit K X F i c D ∧
      ∃ j, gain k * len A (copies (Row k) (copies (Back k r) (K.obj T))) ≤
        C * discrepancy (t.display K X F c) j := by
    have table (s) : (X s).chip.HasTable (μ g code) := by
      intro a b
      change Glyph.act op s (g a) ≫ₐ Glyph.act op s (g b) = _
      rw [Glyph.table, μ]
      cases Glyph.mu (g a) (g b) with
      | none => rfl
      | some w =>
        change _ = Glyph.act op s (g (code w))
        rw [decode]
        rfl
    obtain ⟨shift,balance,large⟩ := plan (fun y => (X (c y)).chip)
      (fun y => hp _) (fun y => table _) (t.layout K X c) tp
    refine ⟨⟨balance, fun w => ?_⟩, large⟩
    rw [← decode w]
    exact shift (code w)
  obtain ⟨j,l⟩ := (eval (fun _ => false)).2
  refine t.proto K X F i (key j) (eval _).1 dp ?_ ?_
  · rw [t.gap_flip K X F (((Glyph.aligned op ha).reindex g)) _ (fun _ => false)]
    exact enough (posCopies _ (posCopies _ tp)) cp dp huge
      (l.trans (mul_le_mul_of_nonneg_left (charge ..) cp.le))
  · intro S h
    exact ⟨h.seed _, fun _ s a => Glyph.writes h s _ (g a)⟩

end

theorem light [Fintype ι] (hp : ∀ s, 0 < len A (H s)) (ha : Aligned (point op))
    {B} {mark : FlagMark A} (seed : SeedMarked B mark) {δ : ℝ} (dp : 0 < δ) :
    ∃ K : Kit op, mark K.flag ∧ K.Proto δ := by
  let b := Fintype.card (Glyph ι)
  let L := Fin (2^b - b)
  let code : Glyph ι → Glyph ι ⊕ L := Sum.inl
  let g : Glyph ι ⊕ L → Glyph ι := Sum.elim id (fun _ => none)
  have card : Fintype.card (Glyph ι ⊕ L) = 2^b := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_sub_of_le Nat.lt_two_pow_self.le
  obtain ⟨D,C,cp,k₀,t⟩ := programs B (code none) (μ g code) card
  let M := 18 * D * (C * 2) / δ
  obtain ⟨k₁,h⟩ := gain_large (M + 1) (by unfold M; positivity)
  let k := max k₀ k₁
  have huge : 18 * D * (C * 2) < δ * gain k :=
    (div_lt_iff₀' dp).mp ((lt_add_one M).trans_le (h k (le_max_right ..)))
  obtain ⟨i,r,P,p,m,F,l,plan⟩ := t k (le_max_left ..) seed
  refine ⟨⟨P,_,m,F⟩, l, from_program op g code (fun _ => rfl) ?_ ha cp dp huge p F i plan⟩
  intro s
  rw [Glyph.double_len]
  exact mul_pos (hp s) (by norm_num)

end OAI.NumberTheory.Langlands.Law.Swap
