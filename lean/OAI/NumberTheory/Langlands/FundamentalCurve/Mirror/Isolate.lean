module

public import OAI.NumberTheory.Langlands.ED.Code.Slices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon

/-! Phase character isolation; cf `ED.Code.UnaryProof.Decompose`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


variable [Phases] [PhaseLaws] [Division] [TorsionData] [UnaryLaws]
variable {V : Type} [AddCommGroup V] [Module K0 V] {ι : Type} [Fintype ι]

lemma char_isolate {u : ι → P} (hu : Function.Injective (red ∘ u)) (v : ι → V)
    (h : ∀ l, Period l → ∑ i, phase l (u i) ^ 2 • v i = 0) (i) :
    v i = 0 := by
  let χ (i) (l : lattice) := phase l (u i)^2
  have hi : Function.Injective χ := by
    intro i j e
    refine hu (red_eq_iff.mpr ((phase_detect _).mpr (fun l hl => ?_)))
    have he : phase l (u i)^2 = phase l (u j)^2 := congrFun e ⟨l,hl⟩
    rw [phase_sub_right, div_pow, he, div_self (pow_ne_zero _ (phase_ne _ _))]
  let A (l : lattice) : Module.End K0 (lattice → V) :=
    ⟨⟨fun f t => f (l+t), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hh (i) : (fun t => χ i t • v i) = 0 := by
    refine eigen_independent A χ hi (v := fun i t => χ i t • v i) ?_ ?_ i
      (Finset.mem_univ _)
    · intro j _ l
      ext t
      show χ j (l+t) • v j = χ j l • χ j t • v j
      simp [χ,phase_add_left,mul_pow,mul_smul]
    · ext t; simpa [Finset.sum_apply,χ] using h t t.property
  simpa [χ] using congrFun (hh i) 0

omit [Division] [TorsionData] [UnaryLaws] in
lemma phase_bend (d : ℤ) (u x l : P) :
    phase (-u) (x+l) * multiplier d u l x =
      multiplier d 0 l x * (phase l u ^ 2 * phase (-u) x) := by
  simp only [multiplier, phase_add_right, phase_zero_right, phase_neg_left, phase_swap u l,
    inv_inv]
  ring

lemma deck_isolate {u : ι → P} (hu : Function.Injective (red ∘ u))
    (d : ℤ) (f : ι → P → V) (s)
    (hf : ∀ l, Period l → ∀ i, f i (s+l) = multiplier d (u i) l s • f i s)
    (hz : ∀ x, red x = red s → ∑ i, phase (-u i) x • f i x = 0) (i) :
    f i s = 0 := by
  rw [← smul_eq_zero_iff_right (phase_ne (-u i) s)]
  refine char_isolate hu (fun i => phase (-u i) s • f i s) (fun l hl => ?_) i
  rw [← smul_eq_zero_iff_right (multiplier_ne d 0 l s)]
  have H := hz (s+l) (by simp [hl])
  simpa only [hf l hl, Finset.smul_sum, smul_smul, phase_bend] using H

lemma deck_isolate_cut {u : ι → P} (hu : Function.Injective (red ∘ u))
    {C : Ac.{0}} [Abel C] [Space C] {X : C} {A : Sb X}
    (d : ℤ) (f : ι → P → El X) (s)
    (hf : ∀ l, Period l → ∀ i, f i (s+l) = multiplier d (u i) l s • f i s)
    (hz : ∀ x, red x = red s → ∑ i, phase (-u i) x • f i x ∈ A) (i) :
    f i s ∈ A := by
  rw [← A.proj_eq_zero]
  refine deck_isolate hu d (fun i x => A.proj (f i x)) s
    (fun l hl i => by rw [hf _ hl, Space.map_smul]) (fun x hx => ?_) i
  simpa only [Mor.map_sum,Space.map_smul] using A.proj_eq_zero.mpr (hz x hx)

omit [Division] [TorsionData] [UnaryLaws] in
lemma phase_int (n : ℤ) (x y : P) : phase (n*x) y = phase x (n*y) := by
  simp only [← zsmul_eq_mul, phase_zsmul_left, phase_zsmul_right]

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
