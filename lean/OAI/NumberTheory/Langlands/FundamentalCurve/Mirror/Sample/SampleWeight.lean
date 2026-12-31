module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sample

/-!
# Diagonal interpolation for raw samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

namespace Sample

lemma anchor_inj (d) : Function.Injective (red ∘ anchor d) := by
  have e i : red (anchor d i) = Infinite.natEmbedding DeckMod i.val :=
    (red_surjective _).choose_spec
  intro i j h
  simp only [Function.comp_apply,e] at h
  exact Fin.ext ((Infinite.natEmbedding DeckMod).injective h)

variable [Division] [TorsionData]

lemma weight_code [Phases] [UnaryLaws] {d} (hd : 0 < d) (u i) :
    weight d i ∈ code (d-1) (u - offset d u i) := by
  have he : weight d i = ∏ j ∈ Finset.univ.erase i, fun s => thetaFn (s + -anchor d j) := by
    funext s
    simp [weight,Finset.prod_apply,sub_eq_add_neg]
  rw [he,offset]
  have h := code_prod (s := Finset.univ.erase i) (fun j _ => theta_shift (-anchor d j))
  simp only [Finset.sum_const,Finset.sum_neg_distrib,nsmul_eq_mul,mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin] at h
  rw [show (↑(d.toNat-1):ℤ) = d-1 from by omega] at h
  rwa [sub_add_eq_sub_sub,sub_self,zero_sub]

variable [TorsionLaws] {d : ℤ}

lemma weight_ne (i) (s) (h : ∀ j, j ≠ i → red s ≠ red (anchor d j)) :
    weight d i s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr (fun j hj hz => ?_)
  exact h j (Finset.mem_erase.mp hj).1 (red_eq_iff.mpr ((TorsionLaws.zero_iff _).mp hz))

lemma weight_anchor (d) (i) : weight d i (anchor d i) ≠ 0 :=
  weight_ne i _ (fun _ hj hz => hj (anchor_inj d hz.symm))

lemma weight_zero {i j} (h : i ≠ j) : weight d i (anchor d j) = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ j⟩) (by
    rw [TorsionLaws.zero_iff,sub_self]
    exact period_zero)

variable {C : Ac.{0}} [Abel C] [Space C] {X : C}

lemma column_anchor (F : P → Mor X X) (d u i) (x) :
    column F d u (anchor d i) x = weight d i (anchor d i) •
      F (anchor d i + offset d u i) (bipro.proj (fun _ => X) i x) := by
  rw [column,bipro.desc_apply,Finset.sum_eq_single i _ (by simp)]
  · simp
  · intro j _ hj
    simp [weight_zero hj]

variable {F : P → Mor X X}

lemma anchor_bijective (h : ∀ s, (F s).IsIso) (d u) :
    Function.Bijective (fun x i => column F d u (anchor d i) x) := by
  constructor
  · intro x y e
    refine bipro.el_ext (fun i => ?_)
    have hi := congrFun e i
    dsimp only at hi
    rw [column_anchor,column_anchor] at hi
    exact (h _).monic (smul_right_injective _ (weight_anchor d i) hi)
  · intro y
    choose x ex using fun i =>
      (h (anchor d i + offset d u i)).epic ((weight d i (anchor d i))⁻¹ • y i)
    refine ⟨bipro.tuple x, funext fun i => ?_⟩
    dsimp only
    rw [column_anchor,bipro.proj_tuple,ex,smul_inv_smul₀ (weight_anchor d i)]

end Sample

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
