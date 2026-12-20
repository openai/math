module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Paint
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Phases and finite duality. -/

open Real

def twine (n : ℕ) : Phase := .ofMul (Circle.exp (2*π / n))

lemma glow_twine (n : ℕ) :
    glow (twine n) = Complex.exp (2*π*Complex.I / n) := by
  simp [glow, twine]; ring_nf

variable {n : ℕ} {x : Phase}

lemma twine_root (h : 0 < n) : IsPrimitiveRoot (glow (twine n)) n := by
  rw [glow_twine]; exact Complex.isPrimitiveRoot_exp n h.ne'

lemma twine_order (h : 0 < n) : addOrderOf (twine n) = n := by
  rw [addOrderOf_eq_iff h]
  refine ⟨?_, fun m lt pos e ↦ lt.not_ge (Nat.le_of_dvd pos
    ((twine_root h).dvd_of_pow_eq_one _ (by rw [← glow_nsmul,e,glow_zero])))⟩
  rw [← glow_eq_one, glow_nsmul]
  exact (twine_root h).pow_eq_one

lemma twine_multiple (h : 0 < n) (e : n • x = 0) : ∃ k : ℕ, x = k • twine n := by
  have : NeZero n := ⟨h.ne'⟩
  rw [← glow_eq_one, glow_nsmul] at e
  obtain ⟨k,_,hk⟩ := (twine_root h).eq_pow_of_pow_eq_one e
  exact ⟨k,glow_injective (by rw [glow_nsmul,hk])⟩

def knots (n : ℕ) := AddSubgroup.zmultiples (twine n)

lemma knots_card (h : 0 < n) : Nat.card (knots n) = n :=
  (Nat.card_zmultiples _).trans (twine_order h)

lemma knots_finite (h : 0 < n) : Finite (knots n) :=
  (Nat.card_pos_iff.mp (by rwa [knots_card h])).2

lemma sub_card_kill {A : Type*} [AddGroup A] {H : AddSubgroup A} {x : A}
    (hx : x ∈ H) : Nat.card H • x = 0 :=
  congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x,hx⟩ : H)))

lemma knots_iff (h : 0 < n) : x ∈ knots n ↔ n • x = 0 :=
  ⟨fun hx ↦ by simpa [knots_card h] using sub_card_kill hx, fun e ↦ by
    obtain ⟨k,rfl⟩ := twine_multiple h e
    exact (knots n).nsmul_mem (AddSubgroup.mem_zmultiples _) _⟩

lemma phase_iff (H : AddSubgroup Phase) [Finite H] :
    x ∈ H ↔ Nat.card H • x = 0 := by
  have h : 0 < Nat.card H := Nat.card_pos
  have := knots_finite h
  have e : H = knots (Nat.card H) :=
    AddSubgroup.eq_of_le_of_card_ge
      (fun _ hx ↦ (knots_iff h).mpr (sub_card_kill hx)) (knots_card h).le
  rw [← knots_iff h, ← e]

variable {A : Type*} [AddCommGroup A] [Finite A]

def toneEquiv : (A →+ Phase) ≃ AddChar A ℂ :=
  AddChar.toAddMonoidHomEquiv.symm.trans AddChar.circleEquivComplex.toEquiv

lemma tone_apply (χ : A →+ Phase) (a : A) : toneEquiv χ a = glow (χ a) := rfl

instance tones_finite : Finite (A →+ Phase) :=
  Finite.of_equiv _ toneEquiv.symm

lemma tone_sum [Fintype (A →+ Phase)] (a : A) :
    ∑ χ : A →+ Phase, glow (χ a) = if a = 0 then (Nat.card A : ℂ) else 0 := by
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card, ← AddChar.sum_apply_eq_ite, ← toneEquiv.sum_comp]
  rfl

lemma tone_separate {a : A} (h : ∀ χ : A →+ Phase, χ a = 0) : a = 0 := by
  refine AddChar.forall_apply_eq_zero.mp fun ψ ↦ ?_
  obtain ⟨χ,rfl⟩ := toneEquiv.surjective ψ
  rw [tone_apply,h,glow_zero]

lemma tone_hit (a : A) (h : addOrderOf a • x = 0) :
    ∃ χ : A →+ Phase, χ a = x := by
  let f : (A →+ Phase) →+ Phase := ⟨⟨fun χ ↦ χ a,rfl⟩,fun _ _ ↦ rfl⟩
  have d : addOrderOf a ∣ Nat.card f.range :=
    addOrderOf_dvd_of_nsmul_eq_zero (tone_separate fun χ ↦ by
      rw [map_nsmul]
      exact sub_card_kill (H := f.range) ⟨χ,rfl⟩)
  change x ∈ f.range
  obtain ⟨k,hk⟩ := d
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  rw [phase_iff,hk,mul_comm, mul_smul,h,smul_zero]
