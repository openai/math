module
public import OAI.NumberTheory.ShaAV.Line.Sections
public import OAI.NumberTheory.ShaAV.Line.Full

/-!
# The hyperplane line bundle
-/

public section
noncomputable section

namespace SAV.PV

variable (X : PV)

theorem var_lead_ne (x : X) : X.var (X.lead x) x ≠ 0 := by
  rw [var, coord_lead]
  exact one_ne_zero

private theorem exists_hyper : ∃ L : X.Line, ∀ i, X.var i ∈ L.Γ := by
  let t (x : X) := X.var (X.lead x)
  have ht x : t x ∈ X.forms 1 := X.var_mem _
  obtain ⟨L, h⟩ := Line.exists_line t
    (fun x => X.eventually_ne_zero (ht x) (X.var_lead_ne x))
    (fun x => Filter.Eventually.of_forall fun y =>
      X.regAt_div (ht x) (ht y) (X.var_lead_ne y))
  exact ⟨L, fun i x => ((h x).test (X.var_lead_ne x)).mpr
    (X.regAt_div (X.var_mem i) (ht x) (X.var_lead_ne x))⟩

/-- O(1), characterized by regularity of normalized coordinates. -/
def hyper : X.Line := X.exists_hyper.choose

theorem var_mem_Γ (i : X.ι) : X.var i ∈ X.hyper.Γ :=
  X.exists_hyper.choose_spec i

theorem eq_hyper {L : X.Line} (h : ∀ i, X.var i ∈ L.Γ) : L = X.hyper :=
  Line.ext (fun x => ⟨_, h (X.lead x) x, X.var_mem_Γ _ x, X.var_lead_ne x⟩)

theorem regAt_hyper_pow {d : ℕ} {f : X → ℂ} {x : X} {i : X.ι}
    (hi : X.var i x ≠ 0) :
    (X.hyper ^ d).RegAt x f ↔ X.RegAt x (f / X.var i ^ d) :=
  ((X.var_mem_Γ i x).pow d).test (pow_ne_zero _ hi)

theorem forms_le_Γ (d : ℕ) : X.forms d ≤ (X.hyper ^ d).Γ := by
  intro f hf x
  have hg : X.var (X.lead x) ^ d ∈ X.forms d := by
    simpa using X.pow_mem (X.var_mem (X.lead x)) d
  exact (X.regAt_hyper_pow (X.var_lead_ne x)).mpr
    (X.regAt_div hf hg (pow_ne_zero _ (X.var_lead_ne x)))

variable {X}

theorem Full.Γ_eq (h : X.Full) (d : ℕ) : (X.hyper ^ d).Γ = X.forms d :=
  le_antisymm
    (fun f hf => h d f (fun x _ hi => (X.regAt_hyper_pow hi).mp (hf x)))
    (X.forms_le_Γ d)

theorem full_of_Γ_le (h : ∀ d : ℕ, (X.hyper ^ d).Γ ≤ X.forms d) : X.Full :=
  fun d _ hf => h d (fun x =>
    (X.regAt_hyper_pow (X.var_lead_ne x)).mpr (hf x _ (X.var_lead_ne x)))

/-- Clearing a local section to a form. -/
theorem Line.RegAt.exists_mul_form {d : ℕ} {f : X → ℂ} {x : X}
    (hf : (X.hyper ^ d).RegAt x f) :
    ∃ e g, g ∈ X.forms e ∧ g x ≠ 0 ∧ f * g ∈ X.forms (d + e) := by
  let t := X.var (X.lead x) ^ d
  have ht : t ∈ X.forms d := by
    simpa using X.pow_mem (X.var_mem (X.lead x)) d
  have ht' : t x ≠ 0 := pow_ne_zero _ (X.var_lead_ne x)
  have hs : X.RegAt x (f / t) := (X.regAt_hyper_pow (X.var_lead_ne x)).mp hf
  obtain ⟨e, g, hg, hg', h⟩ := hs
  refine ⟨_, _, X.mul_mem ht hg, mul_ne_zero ht' hg', ?_⟩
  have he : f * (t * g) = t * (t * (g * (f / t))) := by
    funext y
    simp only [Pi.mul_apply, Pi.div_apply]
    by_cases h0 : t y = 0
    · simp [h0]
    · rw [mul_left_comm (t y) (g y), mul_div_cancel₀ _ h0]
      ac_rfl
  rw [he]
  exact X.mul_mem ht (X.mul_mem ht h)

end SAV.PV
