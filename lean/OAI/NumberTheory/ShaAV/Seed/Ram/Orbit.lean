module

public import OAI.NumberTheory.ShaAV.Twist.Field
public import OAI.NumberTheory.ShaFiniteness.Adelic.World
import OAI.NumberTheory.ShaFiniteness.Adelic.Small
import OAI.NumberTheory.ShaFiniteness.Adelic.Discriminant


public section

namespace SAV.Action

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Module Real

variable {F K : Amb} [NumberField F] [NumberField K] {α : Type*} (A : Action F α) {x : α}

lemma orbit_span (hK : F ≤ K) (hx : A.Smooth x)
    (S : Set (α → ℂ))
    (hS : Submodule.span ℂ ((fun f => fun Q : A.orbit K x => f Q.val) '' S) = ⊤)
    (hcov : ∀ f ∈ S, ∀ g : fixer F, Fixes g.val K → f (A.act g x) = g.val (f x))
    (U : Set K) (hU : Submodule.span ℚ U = ⊤) :
    Submodule.span ℚ {y : A.field K x | ∃ f ∈ S, ∃ u ∈ U, y.val = f x * u.val} = ⊤ := by
  -- Choose bases from each spanning family.
  let O := A.orbit K x
  letI : Fintype O := (hx.finite_orbit K).fintype
  obtain ⟨b, hb⟩ := exists_basis_subset (finBasis ℂ (O → ℂ)) hS
  choose f hf he using hb
  obtain ⟨a, ha⟩ := exists_basis_subset (finBasis ℚ K) hU
  let L := A.field K x
  haveI : NumberField L := hx.numberField_field K
  have mem (i) : f i x ∈ L := by
    refine mem_iff_fixed.mpr fun g hg => ?_
    let g' : fixer F := ⟨g, hg.mono (A.base_le_field K x)⟩
    have h := (hx.fixes_field_iff (K := K) g').mp hg
    change g'.val _ = _
    rw [← hcov _ (hf i) g' h.1, h.2]
  let I := Fin (finrank ℂ (O → ℂ))
  let J := Fin (finrank ℚ K)
  let v (p : I × J) : L := ⟨_, L.mul_mem (mem p.1) (A.le_field K x (a p.2).property)⟩
  have li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let d (i : I) := ∑ j : J, c (i, j) • a j
    have eq : ∑ i, (d i).val * f i x = 0 := by
      have eh := congrArg L.val hc
      rw [map_sum, map_zero, Fintype.sum_prod_type] at eh
      rw [← eh]
      refine Finset.sum_congr rfl fun i _ => ?_
      change K.val (∑ _, _) * _ = _
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_rat_smul, map_rat_smul, smul_mul_assoc, mul_comm (K.val _)]
      rfl
    -- Transport the dependence to the whole orbit.
    have vec : ∑ i, (d i).val • b i = 0 := by
      funext P
      obtain ⟨g, hg, hP⟩ := A.mem_orbit.mp P.property
      have eg := congrArg g.val eq
      rw [map_sum, map_zero] at eg
      rw [Finset.sum_apply, Pi.zero_apply, ← eg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← he, map_mul, hg _ (d i).property,
        ← hcov _ (hf i) g hg, hP]
    rintro ⟨i, j⟩
    have hz : d i = 0 :=
      Subtype.ext (Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun i => (d i).val) vec i)
    exact Fintype.linearIndependent_iff.mp a.linearIndependent (fun j => c (i, j)) hz j
  have hv : Submodule.span ℚ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card li, Fintype.card_prod]
    dsimp only [I, J, L]
    rw [Fintype.card_fin, Fintype.card_fin, hx.finrank_field hK,
      finrank_fintype_fun_eq_card]
    change _ = O.ncard * _
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine top_unique (hv.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact ⟨_, hf i, _, ha j, rfl⟩

lemma orbit_discr_eval (hK : F ≤ K) (hx : A.Smooth x)
    [NumberField (A.field K x)]
    (S : Set (α → ℂ))
    (hS : Submodule.span ℂ ((fun f => fun Q : A.orbit K x => f Q.val) '' S) = ⊤)
    (hcov : ∀ f ∈ S, ∀ g : fixer F, Fixes g.val K → f (A.act g x) = g.val (f x))
    {B : World → ℝ} (hB : WFinite B)
    (hb : ∀ f ∈ S, ∀ w : World, w.v (f x) ≤ exp (B w)) :
    rdLog (A.field K x) ≤
      2 * (asum B + (adelicCost K + 1) + log (finrank ℚ (A.field K x))) := by
  rw [← asum_winf (adelicCost K + 1), ← asum_add]
  apply discr_bound _ _ (hB.add (.winf _))
  apply top_unique
  rw [← A.orbit_span hK hx S hS hcov _ (small_span K)]
  apply Submodule.span_mono
  rintro y ⟨f, hf, u, hu, e⟩ w
  rw [e, map_mul, exp_add]
  refine mul_le_mul (hb f hf w) ?_ (w.v.nonneg _) (exp_pos _).le
  have h := hu (place K w)
  cases w <;> exact h

end SAV.Action
