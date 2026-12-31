module

public import OAI.NumberTheory.Langlands.GM.Height

/-!
# Freedom to assign heights on simple roots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


abbrev Key (G : Subgroup Aˣ) := {α : Weight G // Simple α}

lemma key_independent (h : Diadem G) :
    LinearIndependent ℚ (fun i : Key G => i.val.val) := by
  let v := fun i : Key G => i.val.val
  rw [linearIndependent_iff']
  intro s c he i hi
  let u (d : Key G → ℚ) := ∑ j ∈ s, d j • v j
  have aux (d) (hd : ∀ j, 0 ≤ d j) (e : u d = 0) : d i = 0 := by
    by_contra hne
    have ht (j : Key G) : 0 < (summit G).val ⬝ᵥ v j := j.property.up
    have : 0 < (summit G).val ⬝ᵥ u d := by
      simp only [u, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      apply Finset.sum_pos' (fun j _ => mul_nonneg (hd j) (ht j).le)
      exact ⟨i, hi, mul_pos (lt_of_le_of_ne (hd i) (Ne.symm hne)) (ht i)⟩
    simp [e] at this
  let p j := (c j)⁺
  let m j := (c j)⁻
  have heq : u p = u m := by
    simp only [← sub_eq_zero (a := u p) (b := u m), u, p, m, ← Finset.sum_sub_distrib,
      ← sub_smul, posPart_sub_negPart]
    exact he
  have hz : u p = 0 := by
    apply dotProduct_self_eq_zero.mp
    refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    nth_rw 2 [heq]
    unfold u
    rw [sum_dotProduct]
    simp only [dotProduct_sum]
    refine Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun k _ => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    by_cases e : j = k
    · subst k
      rcases le_total (c j) 0 with h'|h'
      · simp [p, posPart_eq_zero.mpr h']
      · simp [m, negPart_eq_zero.mpr h']
    exact mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos (negPart_nonneg _)
        (j.property.angle h k.property (fun he => e (Subtype.ext he))))
  calc
    c i = p i - m i := (posPart_sub_negPart _).symm
    _ = 0 := by
      rw [aux p (fun _ => posPart_nonneg _) hz,
        aux m (fun _ => negPart_nonneg _) (heq ▸ hz), sub_self]

lemma key_free (h : Diadem G) (b : Key G → ℂ) :
    ∃ z : Ht G, ∀ i : Key G, z i.val = b i := by
  obtain ⟨f, hf⟩ := ((Finsupp.linearCombination ℚ b).comp (key_independent h).repr).exists_extend
  refine ⟨f.toAddMonoidHom.comp (weightModule G).subtype.toAddMonoidHom, fun i => ?_⟩
  have e := LinearMap.congr_fun hf ⟨i.val.val, Submodule.subset_span ⟨i, rfl⟩⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (key_independent h).repr_eq_single i _ rfl,
    Finsupp.linearCombination_single, one_smul] at e
  exact e
