module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.Ram.Pair
public import OAI.NumberTheory.Langlands.Ram.Profile
public import OAI.NumberTheory.Langlands.PadicLocalField

/-!
# Herbrand functions

For any finite extension L/K of nonarchimedean local fields,
`phi K L` and `psi K L` are the mutually inverse re-numberings. In
the Galois case, phi takes lower to upper numbering. In general,
psi converts upper indices over K to upper indices over L.

Both are defined on negative numbers by the identity.

In fact we define these without the embedding, by composing
profiles computed from contacts over the p-adic field. Agreement
with the relative contact formula follows by transitivity (later).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

section Relative

variable [Algebra K L] [NormSMulClass K L]

private abbrev raw (x : ℝ) :=
  profile (ramIndex K L)
    (fun σ : L →ₐ[K] AlgClosure L ↦ pair K (algebraMap L (AlgClosure L)) σ)
    x

private lemma raw_spec :
    StrictMono (raw K L) ∧ Function.Surjective (raw K L) := by
  have := LocalFld.finiteDimensional K L
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have h : ∃ σ : L →ₐ[K] AlgClosure L, pair K (algebraMap L (AlgClosure L)) σ = ⊤ :=
    ⟨IsScalarTower.toAlgHom .., pair_self K _⟩
  exact ⟨profile_strictMono he h, profile_surjective he h⟩

/-- Profile computed from relative contacts. -/
def relative : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (raw_spec K L).1 (raw_spec K L).2

theorem relative_eq_profile (x : ℝ) :
    relative K L x = profile (ramIndex K L)
      (fun σ : L →ₐ[K] AlgClosure L ↦ pair K (algebraMap L (AlgClosure L)) σ) x := by
  unfold relative
  exact Eq.refl _

lemma relative_of_nonpos {x : ℝ} (hx : x ≤ 0) : relative K L x = x := by
  rw [relative_eq_profile, profile_of_nonpos _ _ hx]

end Relative

/-- Profile over the p-adic field. -/
@[expose] def absolute : ℝ ≃o ℝ :=
  letI := resAlgebra K
  relative ℚ_[(resChar K).val] K

lemma absolute_of_nonpos {x : ℝ} (hx : x ≤ 0) : absolute K x = x :=
  letI := resAlgebra K
  relative_of_nonpos _ K hx

/-- Herbrand function (lower to upper). -/
@[expose] def phi : ℝ ≃o ℝ :=
  (absolute L).trans (absolute K).symm

/-- Inverse Herbrand function. -/
@[expose] def psi : ℝ ≃o ℝ := (phi K L).symm

lemma phi_of_nonpos {x : ℝ} (hx : x ≤ 0) : phi K L x = x := by
  rw [phi, OrderIso.trans_apply, absolute_of_nonpos L hx]
  apply (absolute K).injective
  rw [OrderIso.apply_symm_apply, absolute_of_nonpos K hx]

@[simp] lemma phi_psi (x : ℝ) : phi K L (psi K L x) = x := (phi K L).apply_symm_apply x

@[simp] lemma psi_phi (x : ℝ) : psi K L (phi K L x) = x := (phi K L).symm_apply_apply x

lemma psi_of_nonpos {x : ℝ} (hx : x ≤ 0) : psi K L x = x := by
  apply (phi K L).injective
  rw [phi_psi, phi_of_nonpos K L hx]

@[simp] lemma phi_zero : phi K L 0 = 0 := phi_of_nonpos K L le_rfl
@[simp] lemma psi_zero : psi K L 0 = 0 := psi_of_nonpos K L le_rfl

@[simp] lemma phi_nonneg {x : ℝ} : 0 ≤ phi K L x ↔ 0 ≤ x := by
  simpa using (phi K L).le_iff_le (x := 0) (y := x)

@[simp] lemma psi_nonneg {x : ℝ} : 0 ≤ psi K L x ↔ 0 ≤ x := by
  simpa using (psi K L).le_iff_le (x := 0) (y := x)

lemma phi_symmetry : phi K L = psi L K := by rfl

@[simp] lemma psi_self (x : ℝ) : psi K K x = x :=
  (absolute K).symm_apply_apply x

@[simp] lemma phi_self (x : ℝ) : phi K K x = x := psi_self K x

variable (M : Type) [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]

lemma phi_trans (x : ℝ) :
    phi K L (phi L M x) = phi K M x := by
  simp [phi]

lemma psi_trans (x : ℝ) :
    psi L M (psi K L x) = psi K M x :=
  phi_trans M L K x

/-- Contact height in K units at an upper cost, i.e., at one plus
an upper index. -/
@[expose] def height (c : ℝ) : ℝ := (psi K L (c - 1) + 1) / ramIndex K L

variable [Algebra K L] [NormSMulClass K L] in
lemma height_strictMono : StrictMono (height K L) := by
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  intro x y h
  unfold height
  rw [div_lt_div_iff_of_pos_right he, add_lt_add_iff_right, OrderIso.lt_iff_lt]
  exact sub_lt_sub_right h 1

lemma height_of_le_one {c : ℝ} (h : c ≤ 1) :
    height K L c = c / ramIndex K L := by
  rw [height, psi_of_nonpos K L (sub_nonpos.mpr h), sub_add_cancel]

@[simp] lemma height_zero : height K L 0 = 0 := by
  rw [height_of_le_one K L zero_le_one, zero_div]

@[simp] lemma height_one : height K L 1 = 1 / ramIndex K L :=
  height_of_le_one K L le_rfl

variable [Algebra K L] [NormSMulClass K L] in
lemma height_pos {c : ℝ} : 0 < height K L c ↔ 0 < c := by
  simpa using (height_strictMono K L).lt_iff_lt (a := 0) (b := c)

end OAI.NumberTheory.Langlands.Ram
