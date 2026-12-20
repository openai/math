module
public import OAI.NumberTheory.ShaFiniteness.Twist.Field
import OAI.NumberTheory.ShaFiniteness.Adelic.Discriminant

/-!
# Relative spanning over an orbit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Function Module

variable {E : Geo} (T : Twist E) (K : Amb) [NumberField K] (X : Pt)

lemma orbit_span (hX : X ∈ Algebraic E)
    (S : Set (Pt → ℂ))
    (hS : Submodule.span ℂ ((fun f => fun Q : T.orbit K X => f Q.val) '' S) = ⊤)
    (hcov : ∀ f ∈ S, ∀ g, Fixes g K → f (T.twist g X) = g (f X))
    (U : Set K) (hU : Submodule.span ℚ U = ⊤) :
    Submodule.span ℚ {y : T.field K X | ∃ f ∈ S, ∃ x ∈ U, y.val = f X * x.val} = ⊤ := by
  let O := T.orbit K X
  let : Fintype O := (T.finite_orbit K hX).fintype
  obtain ⟨b,hb⟩ := exists_basis_subset (finBasis ℂ (O → ℂ)) hS
  choose f hf he using hb
  obtain ⟨a,ha⟩ := exists_basis_subset (finBasis ℚ K) hU
  let L := T.field K X
  have : NumberField L := T.numberField_field K hX
  have mem (i) : f i X ∈ L := by
    refine mem_iff_fixed.mpr fun g hg => ?_
    have h := (T.fixes_field_iff hX).mp hg
    rw [← hcov _ (hf i) g h.1,h.2]
  let I := Fin (finrank ℂ (O → ℂ))
  let J := Fin (finrank ℚ K)
  let v (p : I × J) : L := ⟨_,L.mul_mem (mem p.1) (T.le_field K X (a p.2).property)⟩
  have li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let d (i : I) := ∑ j : J, c (i,j) • a j
    have eq : ∑ i, (d i).val * f i X = 0 := by
      have eh := congrArg L.val hc
      rw [map_sum,map_zero,Fintype.sum_prod_type] at eh
      rw [← eh]
      refine Finset.sum_congr rfl fun i _ => ?_
      change K.val (∑ _, _) * _ = _
      rw [map_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_rat_smul,map_rat_smul,smul_mul_assoc,mul_comm (K.val _)]
      rfl
    have vec : ∑ i, (d i).val • b i = 0 := by
      funext P
      obtain ⟨g,hg,hP⟩ := T.mem_orbit.mp P.property
      have eg := congrArg g eq
      rw [map_sum,map_zero] at eg
      rw [Finset.sum_apply, Pi.zero_apply, ← eg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← he, map_mul, hg _ (d i).property,
        ← hcov _ (hf i) g hg,hP]
    rintro ⟨i,j⟩
    have hz : d i = 0 :=
      Subtype.ext (Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun i => (d i).val) vec i)
    exact Fintype.linearIndependent_iff.mp a.linearIndependent (fun j => c (i,j)) hz j
  have hv : Submodule.span ℚ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card li,Fintype.card_prod]
    dsimp only [I,J,L]
    rw [Fintype.card_fin,Fintype.card_fin,T.finrank_field K hX,
      finrank_fintype_fun_eq_card]
    change _ = O.ncard * _
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  refine top_unique (hv.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨_,hf i,_,ha j,rfl⟩

end OAI.NumberTheory.ShaFiniteness
