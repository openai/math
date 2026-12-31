module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loom.LoomWord
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wrap
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FairOps
import OAI.NumberTheory.Langlands.FinLaw.Uniform
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Rare digit wrap
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open FinLaw

private lemma carry {A : Type} [Finite A] [Nonempty A]
    {M : ℕ} [NeZero M] (f : A → ZMod M) (e : Equiv.Perm A) (δ : ℤ)
    (h : ∀ x, f (e x) = f x + δ) :
    (unif A).prob {x | ((f (e x)).val : ℤ) ≠ (f x).val + δ} ≤ |(δ : ℝ)| / M := by
  have hp : (0:ℝ)<M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  apply prob_wrap _ (fun x => (f x).val) (fun x => (f (e x)).val) _ hp
  · exact ((Fair.equiv e).expect _).symm
  · intro x
    rw [abs_lt]
    exact_mod_cast (show -(M:ℤ) < (f x).val - (f (e x)).val ∧
        ((f x).val:ℤ) - (f (e x)).val < M by
      have := (f x).val_lt
      have := (f (e x)).val_lt
      omega)
  · intro x hx
    let r : ℤ := (f x).val + δ - (f (e x)).val
    have hn : r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.symm)
    have hm : (r : ZMod M) = 0 := by simp [r,h]
    have hd : (M:ℤ) ∣ r := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hm
    have d : (M:ℤ) ∣ |r| := by
      rcases abs_choice r with h|h <;> simp [h,hd]
    have := Int.le_of_dvd (abs_pos.mpr hn) d
    unfold r at this
    exact_mod_cast this
  · intro x hx
    exact_mod_cast hx

namespace Loom
variable (p : Loom)

lemma rare_clear {v : p.Vec} (hv : p.Short v) :
    (unif _).prob {x | ¬p.clear v x} ≤ 1/p.s.u^900000 := by
  rw [unif_prod,prob_prod_snd]
  apply expect_le
  intro z _
  let e : Equiv.Perm p.Word :=
    Equiv.prodCongr (Equiv.addRight (p.disp v z)) (.refl _)
  let δ := skew z • v
  let E (j : p.Col) := {x | p.digit (e x) j ≠ p.digit x j + δ j}
  refine (prob_cover _ _ E fun x hx => Function.ne_iff.mp hx).trans ?_
  have bound (j : p.Col) : (unif _).prob (E j) ≤ p.s.u^2/p.M := by
    apply (carry (fun x : p.Word => x.1 j) e (δ j) (fun _ => rfl)).trans
    dsimp only [δ,Pi.smul_apply,smul_eq_mul]
    rw [Int.cast_mul,abs_mul,sq]
    gcongr
    · exact p.pos.le
    · exact p.skew_bound z
    · exact hv j
  apply (Finset.sum_le_sum fun j _ => bound j).trans
  simp only [Finset.sum_const,Finset.card_univ,Col,Fintype.card_fin,nsmul_eq_mul]
  growth [p.huge,p.count,p.long]
end Loom
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
