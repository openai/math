module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Defs
import OAI.NumberTheory.Langlands.PeriodDescent
import OAI.NumberTheory.Langlands.TensorBase

/-!
# Detection by period pairings

Cf. `CyclotomicDuality.injective_pair_st`. We give the argument
in a form for use also with coefficients.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

open Module
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]

variable [PeriodRings] [PeriodRingFacts] {i : G →* Gp p} {Y : FRep E G}

open TensorBase

local notation "k" => ℚ_[p]
local notation "B" => BSt p
local notation "S" => E ⊗[k] B

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma vanish (hi : IsOpenMap i) (hy : Y.PotStAdmissible i)
    (L : Dual S (PT k E Y B))
    (he : ∀ g x, L (Y.diag (BSt.rep i) g x) = (BSt.rep i g).baseChange E (L x))
    (hz : ∀ x ∈ Y.DSt i, L x = 0) : L = 0 := by
  obtain ⟨H, ho, hy⟩ := hy
  let j := i.comp H.subtype
  have hj : IsOpen (Set.range j) := by
    change IsOpen (Set.range (i ∘ H.subtype))
    rw [Set.range_comp, show Set.range H.subtype = H from Subtype.range_val]
    exact hi _ ho
  have span : Submodule.span S ((Y.comp H.subtype).DSt j : Set (PT k E Y B)) = ⊤ := hy
  rw [← LinearMap.ker_eq_top, ← top_le_iff, ← span, Submodule.span_le]
  intro x hx
  change L x = 0
  refine coeff_ext fun ℓ => ?_
  rw [map_zero]
  have inv (g : H) : Y.diag (BSt.rep i) g x = x := hx g
  have hr := BSt.regular hj
  obtain ⟨a, ha⟩ := hr.const (x := coeff ℓ (L x)) fun g => by
    change BSt.rep i g _ = _
    rw [← coeff_naturality, ← he, inv]
  change BSt.base j a = _ at ha
  rw [← ha]
  suffices a = 0 by rw [this, map_zero]
  by_contra h
  let b := BSt.base j a⁻¹
  let y := PT.rmul k E Y b x
  have hy' (g : H) : Y.diag (BSt.rep i) g y = y :=
    hr.rmul_mem_periods _ (hr.fixed _) hx g
  have hone : coeff ℓ (L y) = 1 := by
    unfold y
    rw [← PT.one_tmul_smul, map_smul]
    have hc (u : S) : coeff ℓ (((1 : E) ⊗ₜ[k] b) * u) = b * coeff ℓ u := by
      induction u using TensorProduct.inductionOn with
      | add _ _ ih ih' => simp only [map_add, mul_add, ih, ih']
      | tmul => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, coeff_tmul, coeff_tmul,
                    mul_smul_comm]
    rw [smul_eq_mul, hc, ← ha, show b = BSt.base j a⁻¹ from rfl,
      ← map_mul, inv_mul_cancel₀ h, map_one]
  have hall g : coeff ℓ (L (Y.diag (BSt.rep i) g y)) = 1 := by
    rw [he, coeff_naturality, hone, (BSt.action i).one]
  have := H.quotient_finite_of_isOpen ho
  let := Fintype.ofFinite (G ⧸ H)
  have hz' := congrArg (coeff ℓ) (hz _ (PeriodAux.sum_reps_fixed H _ _ Quotient.out_eq y
    (fun g hg => hy' ⟨g, hg⟩)))
  have : CharZero B := ⟨fun _ _ h => Nat.cast_injective (R := k)
    ((algebraMap k B).injective (by rwa [map_natCast, map_natCast]))⟩
  simp [hall, Fintype.card_ne_zero] at hz'

lemma detect_left (hi : IsOpenMap i) (hy : Y.PotStAdmissible i)
    (x : Y.dual.DSt i) (hz : ∀ y : Y.DSt i, PT.dual x.val y.val = 0) : x = 0 := by
  apply Subtype.ext
  change x.val = 0
  refine PT.dual.injective ?_
  rw [map_zero]
  refine vanish hi hy _ (fun g y => ?_) (fun y h => hz ⟨y, h⟩)
  rw [← Y.dual_diag (BSt.action _), x.prop g]

lemma detect_right (hi : IsOpenMap i) (hy : Y.dual.PotStAdmissible i)
    (y : Y.DSt i) (hz : ∀ x : Y.dual.DSt i, PT.dual x.val y.val = 0) : y = 0 := by
  have h := vanish hi hy (PT.dual.toLinearMap.flip y.val) (fun g x => by
      change PT.dual _ _ = (BSt.rep i g).baseChange E (PT.dual x _)
      rw [← Y.dual_diag (BSt.action _), y.prop g]) (fun x hx => hz ⟨x, hx⟩)
  apply Subtype.ext
  change y.val = 0
  rw [← forall_dual_apply_eq_zero_iff S]
  intro L
  obtain ⟨x, rfl⟩ := PT.dual.surjective L
  exact LinearMap.congr_fun h x

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns
