module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerParity
public import OAI.NumberTheory.Transcendence.Arith.Artin.GaloisAPI

/-!
# Brauer induction for Galois representations

A two-of-three property propagates

* from induced characters to all representations,
* from induced totally odd characters to totally odd representations,
* similarly to totally odd irreps nontrivial on N, using only totally
  odd characters nontrivial on the preimage of N,

where N contains the commutator subgroup. In the odd cases put
a totally real hypothesis on both sides.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith
namespace Artin.TwoOfThree

variable {F : IntermediateField ℚ ℂ} [NumberField F]
  {P : Artin qbar (GK F) → Prop} (h : TwoOfThree P)
  (A : Artin qbar (GK F))

private def preSpan {Q : Type} (P : Artin qbar (GK F) → Prop) (q : GK F → Q) :=
  (charSpan P).comap (show (Q → qbar) →+ (GK F → qbar) from
    ⟨⟨fun a g => a (q g), rfl⟩, fun _ _ => rfl⟩)

include h


theorem brauer
    (ht : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (e : F ≤ L) (χ : CFT.GalChar L),
      P (χ.toArtin.ind e)) :
    P A := by
  refine induction_on A h.base ?_ (fun _ _ => h.prod) (fun _ _ e => (h.congr e.character).mp)
  intro A ha
  let K := A.kernel.toSubgroup
  let q := QuotientGroup.mk' K
  have hq := QuotientGroup.mk'_surjective K
  have qc : Continuous q := QuotientGroup.continuous_mk
  let B := A.quotient K le_rfl
  have he : B.comp q qc = A := quotient_comp ..
  have hb : B.Irred := (B.irred_comp q qc hq).mp (he.symm ▸ ha)
  by_cases hk : ⊤ ≤ B.ρ.ker
  · obtain ⟨χ,hχ⟩ := A.exists_toArtin (by
      rw [← he]
      exact hb.dim_of_commutator_le (le_top.trans hk))
    exact (h.congr (hχ.trans χ.toArtin.character_ind_refl.symm)).mpr (ht F _ χ)
  rw [← he, ← h.mem_span]
  refine Brauer.span ⊤ le_top (preSpan P q) ?_ B hb hk
  intro H _ ψ _
  obtain ⟨L,_,e,hL⟩ := exists_GKrel_eq (H.comap q)
    ((isOpen_discrete (H : Set (GK F ⧸ K))).preimage qc)
  obtain ⟨χ,_,hc⟩ := Brauer.inflate q qc hq H ψ (inclusion_GK e)
    (continuous_inclusion_GK e) (isOpenMap_inclusion_GK e)
    ((range_inclusion_GK e).trans hL)
  exact mem_charSpan ((h.congr hc).mp (ht L e χ))


variable [IsTotallyReal F]

theorem relative (ho : A.IsOdd) (ha : A.Irred)
    (N : Subgroup (GK F)) (hn : commutator (GK F) ≤ N) (hk : ¬ N ≤ A.ρ.ker)
    (ht : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsTotallyReal L]
      (e : F ≤ L) (χ : CFT.GalChar L), χ.IsOdd →
      (∃ t, inclusion_GK e t ∈ N ∧ χ t ≠ 1) → P (χ.toArtin.ind e)) :
    P A := by
  let K := A.kernel.toSubgroup
  let q := QuotientGroup.mk' K
  have hq := QuotientGroup.mk'_surjective K
  have qc : Continuous q := QuotientGroup.continuous_mk
  let c := q (archConjK F 1)
  have heq (g t) : A.ρ g = A.ρ t → q g = q t :=
    fun e => (QuotientGroup.eq.mpr ((A.ρ.eq_iff).mp e.symm))
  have hc (g) : q (archConjK F g) = c := heq _ _ ((ho g).trans (ho 1).symm)
  have hz : c ∈ Subgroup.center _ := by
    refine Subgroup.mem_center_iff.mpr (hq.forall.mpr fun t => ?_)
    unfold c
    rw [← map_mul, ← map_mul]
    apply heq
    rw [map_mul,map_mul,ho,mul_neg_one,neg_one_mul]
  have hinv : c*c = 1 := by unfold c; rw [← map_mul, archConjK_mul_self,map_one]

  let B := A.quotient K le_rfl
  have he : B.comp q qc = A := quotient_comp ..
  rw [← he] at ha ho hk ⊢
  have hb : B.Irred := (B.irred_comp q qc hq).mp ha
  have hk' : ¬N.map q ≤ B.ρ.ker := fun h => hk (Subgroup.map_le_iff_le_comap.mp h)
  rw [← h.mem_span]
  refine Brauer.span_neg _ (Brauer.comm_le_map q hq N hn) c hz hinv (preSpan P q)
    ?_ B hb hk' ((isOdd_iff_acts _).mp ho 1)
  rintro H hH ψ hψ ⟨x,⟨g,hg,hx⟩,hne⟩
  obtain ⟨L,_,e,hL⟩ := exists_GKrel_eq (H.comap q)
    ((isOpen_discrete (H : Set (GK F ⧸ K))).preimage qc)
  have hr := (range_inclusion_GK e).trans hL
  obtain ⟨χ,hχ,eχ⟩ := Brauer.inflate q qc hq H ψ (inclusion_GK e)
    (continuous_inclusion_GK e) (isOpenMap_inclusion_GK e) hr
  have : IsTotallyReal L := (totallyReal_iff_archConj L).mpr fun t =>
    show archConjK F t ∈ GKrel F L by rw [hL, Subgroup.mem_comap, hc]; exact hH hz
  obtain ⟨t,rfl⟩ := show g ∈ (inclusion_GK e).range by rw [hr, Subgroup.mem_comap, hx]; exact x.prop
  have ho' : χ.IsOdd := fun s => (hχ (archConjK L s) ⟨c,hH hz⟩ (hc s)).trans hψ
  exact mem_charSpan ((h.congr eχ).mp (ht L e χ ho' ⟨t,hg,(hχ t x hx).symm ▸ hne⟩))


theorem odd_of_irred (ho : A.IsOdd)
    (hi : ∀ B : Artin qbar (GK F), B.IsOdd → B.Irred → P B) :
    P A := by
  induction A using Artin.peel with
  | zero A hd => exact h.of_dim_zero hd
  | step A B C hb e ih =>
    rw [← isOdd_congr e.character, isOdd_prod] at ho
    exact (h.congr e.character).mp (h.prod (hi B ho.1 hb) (ih ho.2))

theorem odd (ho : A.IsOdd)
    (ht : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsTotallyReal L]
      (e : F ≤ L) (χ : CFT.GalChar L), χ.IsOdd → P (χ.toArtin.ind e)) :
    P A := by
  refine h.odd_of_irred A ho fun B ho hb =>
    h.relative B ho hb ⊤ le_top ?_ (fun L _ _ e χ hχ _ => ht L e χ hχ)
  intro hk
  have e := ((isOdd_iff_acts _).mp ho 1).unique
    ((acts_one _).mpr (hk (Subgroup.mem_top _))) hb.dim_pos
  norm_num at e

end Artin.TwoOfThree

end OAI.NumberTheory.Transcendence
