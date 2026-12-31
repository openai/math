module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Local

/-!
# Local transportation between relative quotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {d g b : GL ι ℚ_[p]} {g' b' : GL κ ℚ_[p]}

lemma digit_eq_zero {x : lat g} : digit g b x = 0 ↔ x.val ∈ lat b :=
  Submodule.Quotient.mk_eq_zero _

lemma digit_surjective : Function.Surjective (digit g b) :=
  Submodule.mkQ_surjective _

section Lin

variable {K : Type*} [CommRing K]

@[simp] lemma lin_one (x : ι → K) : lin 1 x = x := one_mulVec x

lemma lin_mul (g h : GL ι K) (x : ι → K) : lin (g * h) x = lin g (lin h x) :=
  (mulVec_mulVec ..).symm

@[simp] lemma lin_inv_apply (g : GL ι K) (x : ι → K) : lin g⁻¹ (lin g x) = x :=
  (lin g).symm_apply_apply _

@[simp] lemma lin_apply_inv (g : GL ι K) (x : ι → K) : lin g (lin g⁻¹ x) = x :=
  LinearEquiv.apply_symm_apply ..

end Lin

lemma mem_lat_mul {x : ι → ℚ_[p]} : x ∈ lat (d * g) ↔ lin d⁻¹ x ∈ lat g := by
  simp only [mem_lat, lin_symm, _root_.mul_inv_rev, lin_mul]

lemma lat_mul_le_mul : lat (d * g) ≤ lat (d * b) ↔ lat g ≤ lat b := by
  change (∀ x, x ∈ _ → x ∈ _) ↔ _
  rw [(lin d).surjective.forall]
  simp only [mem_lat_mul, lin_inv_apply]
  exact Iff.rfl

lemma lat_mul_eq_mul : lat (d * g) = lat (d * b) ↔ lat g = lat b := by
  simp only [le_antisymm_iff, lat_mul_le_mul]

/-- A rectangular map respecting the local lattices. -/
def Carries (d : Matrix κ ι ℚ_[p]) (g : GL ι ℚ_[p]) (g' : GL κ ℚ_[p]) : Prop :=
  ∀ ⦃x⦄, x ∈ lat g → d *ᵥ x ∈ lat g'

@[simp] lemma carries_one : Carries 1 g b ↔ lat g ≤ lat b := by
  simp only [Carries, one_mulVec]
  exact Iff.rfl

lemma carries_val : Carries d.val g b ↔ lat (d * g) ≤ lat b := by
  change Carries _ _ _ ↔ ∀ x, x ∈ _ → x ∈ _
  rw [(lin d).surjective.forall]
  simp only [mem_lat_mul, lin_inv_apply]
  exact Iff.rfl

variable {τ : Type} [Fintype τ] [DecidableEq τ] {g'' b'' : GL τ ℚ_[p]}

lemma Carries.mul {e : Matrix κ ι ℚ_[p]} {f : Matrix τ κ ℚ_[p]} (hf : Carries f g' g'')
    (he : Carries e g g') : Carries (f * e) g g'' := by
  intro x hx; rw [← mulVec_mulVec]; exact hf (he hx)

def latMap (d : Matrix κ ι ℚ_[p]) (hg : Carries d g g') :
    lat g →ₗ[ℤ_[p]] lat g' :=
  (((toLin' d).restrictScalars ℤ_[p]).comp (lat g).subtype).codRestrict
    _ (fun x ↦ hg x.property)

@[simp] lemma latMap_val (d : Matrix κ ι ℚ_[p]) (hg : Carries d g g') (x : lat g) :
    (latMap d hg x).val = d *ᵥ x.val := rfl

def relMap (d : Matrix κ ι ℚ_[p]) (hg : Carries d g g') (hb : Carries d b b') :
    Rel g b →ₗ[ℤ_[p]] Rel g' b' :=
  Submodule.mapQ _ _ (latMap d hg) (fun _ hx ↦ hb hx)

@[simp] lemma relMap_digit (d : Matrix κ ι ℚ_[p]) (hg : Carries d g g')
    (hb : Carries d b b') (x : lat g) :
    relMap d hg hb (digit g b x) = digit g' b' (latMap d hg x) := rfl

lemma relMap_id (hg : Carries 1 g g) (hb : Carries 1 b b) (x : Rel g b) :
    relMap 1 hg hb x = x := by
  obtain ⟨x, rfl⟩ := digit_surjective x
  rw [relMap_digit]
  congr 1
  exact Subtype.ext (one_mulVec _)

lemma relMap_mul {e : Matrix κ ι ℚ_[p]} {f : Matrix τ κ ℚ_[p]}
    (hfg : Carries f g' g'') (hfb : Carries f b' b'')
    (heg : Carries e g g') (heb : Carries e b b') (x : Rel g b) :
    relMap (f * e) (hfg.mul heg) (hfb.mul heb) x = relMap f hfg hfb (relMap e heg heb x) := by
  obtain ⟨x, rfl⟩ := digit_surjective x
  simp only [relMap_digit]
  congr 1
  exact Subtype.ext (mulVec_mulVec ..).symm

variable {g₁ b₁ : GL ι ℚ_[p]}

lemma lat_mul_eq_inv_mul : lat (d * g) = lat b ↔ lat (d⁻¹ * b) = lat g := by
  rw [← lat_mul_eq_mul (d := d⁻¹), inv_mul_cancel_left, eq_comm]

def relEquiv (hg : lat (d * g) = lat g₁) (hb : lat (d * b) = lat b₁) :
    Rel g b ≃ₗ[ℤ_[p]] Rel g₁ b₁ :=
  LinearEquiv.ofLinearMap
    (relMap _ (carries_val.mpr hg.le) (carries_val.mpr hb.le))
    (relMap _ (carries_val.mpr (lat_mul_eq_inv_mul.mp hg).le)
      (carries_val.mpr (lat_mul_eq_inv_mul.mp hb).le))
    (by
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨x, rfl⟩ := digit_surjective x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, relMap_digit]
      congr 1
      exact Subtype.ext (lin_apply_inv d _))
    (by
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨x, rfl⟩ := digit_surjective x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, relMap_digit]
      congr 1
      exact Subtype.ext (lin_inv_apply d _))

lemma relEquiv_apply (hg : lat (d * g) = lat g₁) (hb : lat (d * b) = lat b₁) (x : Rel g b) :
    relEquiv hg hb x = relMap _ (carries_val.mpr hg.le) (carries_val.mpr hb.le) x := rfl

def relMono (hg : lat g ≤ lat g₁) (hb : lat b ≤ lat b₁) :
    Rel g b →ₗ[ℤ_[p]] Rel g₁ b₁ :=
  relMap 1 (carries_one.mpr hg) (carries_one.mpr hb)

lemma relMono_digit (hg : lat g ≤ lat g₁) (hb : lat b ≤ lat b₁) (x : lat g) :
    relMono hg hb (digit g b x) = digit g₁ b₁ ⟨x, hg x.property⟩ := by
  rw [relMono, relMap_digit]
  congr 1
  exact Subtype.ext (one_mulVec _)

lemma relMono_injective (hg : lat g ≤ lat g₁) :
    Function.Injective (relMono hg (le_refl (lat b))) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x, rfl⟩ := digit_surjective x
  rw [relMono_digit, digit_eq_zero, digit_eq_zero]
  exact id

lemma relMono_surjective (hb : lat b ≤ lat b₁) :
    Function.Surjective (relMono (le_refl (lat g)) hb) := by
  rintro y
  obtain ⟨x, rfl⟩ := digit_surjective y
  exact ⟨digit g b x, relMono_digit _ _ _⟩

lemma relMono_exact (hg : lat d ≤ lat g) (hb : lat b ≤ lat d) (x : Rel g b) :
    relMono le_rfl hb x = 0 ↔ ∃ y : Rel d b, relMono hg le_rfl y = x := by
  constructor
  · obtain ⟨x, rfl⟩ := digit_surjective x
    rw [relMono_digit, digit_eq_zero]
    exact fun hx ↦ ⟨digit d b ⟨x, hx⟩, relMono_digit ..⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := digit_surjective y
    rw [relMono_digit, relMono_digit, digit_eq_zero]
    exact y.property

end OAI.NumberTheory.Langlands.LatticeModifications.Period
