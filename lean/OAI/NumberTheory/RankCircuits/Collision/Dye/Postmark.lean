module

public import OAI.NumberTheory.RankCircuits.Collision.Dye.Approx
public import OAI.NumberTheory.RankCircuits.Collision.Dye.Dye

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth Square ScaleSeq
set_option synthInstance.maxSize 4096


namespace Sign
open Igneous

variable (z : Archive)

abbrev sign := dye z (-1)

theorem ok : Dye.Ok z (-1) :=
  ⟨z.main.ok_one.neg, by simp⟩

@[internal] def shade (a : Station) (p : HPrime) (f : IPred (a.k.fin p)) : a.localMat p :=
  1 + -(a.mask f + a.mask f)

def Shadow (p : HPrime) (e : ℕˢ) : Prop :=
  ∃ c, NF.Whole c ∧
    NF.home c ≤ e * p.log + std (|(z.E.rad:ℝ)| + 1) ∧
    ∃ f A, z.main.OkLocal (p := p) A ∧
      z.main.atPrime p (sign z) =
        shade z.main p f * z.main.vertical p (z.main.scalar c) +
        z.main.vertical p (z.main.powMat p e) * A

open Classical
private theorem pack {E : EC.Env} (J : EC.Job E) (p : Nat.Primes) (e : ℕ)
    (h : Letter J p e) {I : Type} [Fintype I] [DecidableEq I] :
    ∃ c : J.K, IsIntegral ℤ c ∧
    house c ≤ e * Real.log p.val + (|(E.rad:ℝ)| + 1) ∧
    ∃ (f : FinEmb J.K p → Prop) (A : FinEmb J.K p → J.Gal → Matrix I I J.K),
      (∀ v : FinEmb J.K p, ∀ (σ : J.Gal) i j, ‖v (σ (A v σ i j))‖ ≤ 1) ∧
      let g := fun v => if f v then (1 : J.Gal → Matrix I I J.K) else 0
      (fun _ σ => if bit J σ then -1 else 1) =
        (1 + -(g+g)) * (fun _ _ => c • 1) +
        (fun _ _ => ((p.val:J.K)^(e:ℤ)) • 1) * A := by
  obtain ⟨c,hc,hs,f,hf⟩ := h
  let m v := if f v then -c else c
  refine ⟨c,hc,hs,f,fun v σ => ((value J σ - m v)/(p.val:J.K)^e) • 1, ?_, ?_⟩
  · intro v σ i j
    dsimp only
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split
    · rw [mul_one,map_div₀,map_pow,map_natCast,map_div₀,map_pow,map_natCast,norm_div]
      exact div_le_one_of_le₀ (hf v σ) (norm_nonneg _)
    · simp
  · dsimp only
    funext v σ
    simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply]
    rw [zpow_natCast]
    rw [show (if bit J σ then -1 else (1 : Matrix I I J.K)) = value J σ • 1 by
      unfold value; cases bit J σ <;> simp]
    have hz : (p.val:J.K)^e ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
    rw [smul_mul_assoc, one_mul, smul_smul, mul_div_cancel₀ _ hz]
    by_cases hv : f v <;> simp [hv,m,sub_smul,add_smul]


private theorem post {p : Nat.Primes} (h : ∀ J : EC.Job z.E, ∀ e, Letter J p e)
    (e : ℕˢ) :
    Shadow z (std p) e := by
  have i := z.main.finite
  unfold Shadow sign
  standardize with i
  let := @Fintype.ofFinite _ i
  exact @pack _ _ _ _ (h _ _) _ this (@Classical.typeDecidableEq _)

theorem postmark : ∃ p : Nat.Primes, z.E.C < p.val ∧ ∀ e, Shadow z (std p) e := by
  obtain ⟨p,hp,h⟩ := exists_prime z.E
  exact ⟨p,hp,post z h⟩

end Sign
end OAI.NumberTheory.RankCircuits.Collision
