module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Gale

/-!
# Gale, at specified faster charges
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos
open Emission Supply PIT DG Lab Pair Illum
set_option autoImplicit false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

/-- The property under the existential in `Gale`. -/
def Squall (f : Starlight) (c : Seal.Mode) (A : f.S.Request)
    (F G : Face) (i : (f.S.theme I).Pad U) (j : TFun N f.H)
    (χ : (f.bare U F i.data c).C → ℂ) (h : I → (f.bare U F i.data c).C → ℂ) (n : ℕ) : Prop :=
  Bora f c A F G i j χ h ∧
    ∀ K, IsCompact K → K ⊆ F.cone.tube →
      ∃ r, 0 < r ∧ ∀ z ∈ K, ∀ t : ℝ, 1 ≤ t →
        Budgeted (f.bare U F i.data c).venue.P χ h (t • z) (r / t ^ n)

variable {f : Starlight} {c : Seal.Mode} {A : f.S.Request}
    {F G : Face} {i : (f.S.theme I).Pad U} {j : TFun N f.H}
    {χ : (f.bare U F i.data c).C → ℂ} {h : I → (f.bare U F i.data c).C → ℂ}
    {n : ℕ}

lemma Squall.gale (s : Squall f c A F G i j χ h n) :
    Gale f c A F G i j χ n := ⟨_, s⟩

/-- Use also with the Gale coming from `Gale.cloak`. -/
lemma Gale.constant (g : Gale f c A F G i j χ n) (b : Bora f c A F G i j χ (fun _ ↦ χ)) :
    Squall f c A F G i j χ (fun _ ↦ χ) n := by
  obtain ⟨_, _, costs⟩ := g
  refine ⟨b, fun K hc hk ↦ ?_⟩
  obtain ⟨L, hL, s⟩ := costs K hc hk
  exact ⟨_, hL, fun z hz t ht ↦ ⟨(s z hz t ht).cap, fun _ ↦ (s z hz t ht).cap⟩⟩

lemma Bora.rotate (b : Bora f c A F G i j χ h) (a : ℂ) :
    Bora f c A F G i j (a • χ) (a • h) :=
  { b with
    beckons := fun Y X e ↦ (b.beckons Y X e).const_smul a
    admits := by
      intro x _ k z hz i
      obtain ⟨re, im⟩ := b.admits x k hz i
      constructor
      · simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ a.re re) (Submodule.smul_mem _ a.im im)
      · simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im]
        exact Submodule.add_mem _ (Submodule.smul_mem _ a.re im) (Submodule.smul_mem _ a.im re) }

section
omit [Serre.Available] [Db.Law]
variable {C : TriCat.{0}} {ι : Type} {L : Lab ι}
    {P : L.Chart C} {ψ : C → ℂ} {w : I → C → ℂ} {z : ι → ℂ} {B : ℝ}

lemma Budgeted.scale (b : Budgeted P ψ w z B) {a : ℂ} {r : ℝ} (hr : ‖a‖ ≤ r) :
    Budgeted P (a • ψ) (a • w) z (r * B) where
  cap X := by
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul hr (b.cap X) (norm_nonneg _) ((norm_nonneg _).trans hr)
  hi i X := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul hr (b.hi i X) (norm_nonneg _) ((norm_nonneg _).trans hr)

lemma Budgeted.rotate (b : Budgeted P ψ w z B) {a : ℂ} (hr : ‖a‖ ≤ 1) :
    Budgeted P (a • ψ) (a • w) z B := by simpa using b.scale hr

end

lemma Squall.rotate (s : Squall f c A F G i j χ h n) (a : ℂ) :
    Squall f c A F G i j (a • χ) (a • h) n := by
  refine ⟨s.1.rotate _, fun K hc hk ↦ ?_⟩
  obtain ⟨L, hL, o⟩ := s.2 K hc hk
  refine ⟨(‖a‖ + 1) * L, by positivity, fun z hz t ht ↦ ?_⟩
  rw [mul_div_assoc]
  exact (o z hz t ht).scale (le_add_of_nonneg_right zero_le_one)

lemma Squall.smul (s : Squall f c A F G i j χ h n) (r : ℝ) :
    Squall f c A F G i j (r • χ) (r • h) n := s.rotate r

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
