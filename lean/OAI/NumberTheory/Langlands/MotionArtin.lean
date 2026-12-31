module

public import OAI.NumberTheory.Langlands.Gal
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient

/-!
# Artin quotients of the compact group

`LieQuotient.artin` is monotone in the Galois field. At any finer level
there is a projection to its Galois group (`toArtin`).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

namespace GalCompact

/-- Canonical projection at an Artin field. -/
@[expose] def artin (F : GField) : K →ₜ* F.G :=
  ContinuousMonoidHom.comp ⟨F.proj, F.continuous_proj⟩ (gal K)

lemma artin_apply (F : GField) (x : K) :
    artin K F x = F.proj (gal K x) := rfl

lemma artin_surjective (F : GField) : Function.Surjective (artin K F) :=
  F.surjective_proj.comp (gal_surjective K)

@[simp] lemma res_artin {F E : GField} (h : F ≤ E) (x : K) :
    GField.res h (artin K E x) = artin K F x := GField.res_proj ..

end GalCompact

namespace LieQuotient

/-- Artin quotient. -/
def artin (F : GField) : LieQuotient K := ofHom (GalCompact.artin K F)

@[simp] lemma kernel_artin (F : GField) :
    (artin K F).kernel = (GalCompact.artin K F).toMonoidHom.ker := kernel_ofHom _

lemma artin_mono : Monotone (artin K) := by
  intro F E h
  rw [le_iff, kernel_artin, kernel_artin]
  rintro x (hx : GalCompact.artin K E x = 1)
  change GalCompact.artin K F x = 1
  rw [← GalCompact.res_artin K h, hx, map_one]

variable {K}

variable {q r : LieQuotient K} {F E : GField}

/-- Projection at any finer level. -/
def toArtin (h : artin K F ≤ q) : q.G →ₜ* F.G :=
  q.lift (GalCompact.artin K F) (by simpa [le_iff] using h)

@[simp] lemma toArtin_proj (h : artin K F ≤ q) (x : K) :
    toArtin h (q.proj x) = GalCompact.artin K F x := lift_proj ..

lemma toArtin_surjective (h : artin K F ≤ q) : Function.Surjective (toArtin h) := by
  intro σ
  obtain ⟨x, rfl⟩ := GalCompact.artin_surjective K F σ
  exact ⟨_, toArtin_proj h x⟩

@[simp] lemma res_toArtin (h : artin K E ≤ q) (s : F ≤ E) (x : q.G) :
    GField.res s (toArtin h x) = toArtin ((artin_mono K s).trans h) x := by
  obtain ⟨_, rfl⟩ := q.proj_surjective x
  simp

@[simp] lemma toArtin_projOfLE (h : artin K F ≤ q) (s : q ≤ r) (x : r.G) :
    toArtin h (projOfLE s x) = toArtin (h.trans s) x := by
  obtain ⟨_, rfl⟩ := r.proj_surjective x
  simp

end LieQuotient
end OAI.NumberTheory.Langlands
