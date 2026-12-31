module

public import OAI.NumberTheory.Langlands.LatticeModifications.Basis
public import OAI.NumberTheory.Langlands.MGL.Split
public import OAI.NumberTheory.Langlands.AdeleMap

/-!
# The adelic representation and period

We define `W` by its universal characterization over the split adeles.
Existence and uniqueness are to be verified separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix

namespace Rep

open Analysis.Langlands

/-- Shear uniformly within each coordinate. -/
def shearBy {R : Type} [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι]
    (x : R) : GL (FieldSetup.Part × ι) R :=
  blocksR (fun _ ↦ {
    val := transvection .std .triv x
    inv := transvection .std .triv (-x)
    val_inv := by rw [transvection_mul_transvection_same _ _ (by decide), add_neg_cancel,
      transvection_zero]
    inv_val := by rw [transvection_mul_transvection_same _ _ (by decide), neg_add_cancel,
      transvection_zero] })

def finiteOne : Adele ℚ :=
  ⟨(fun | .finite _ => 1 | .infinite _ => 0),
    Filter.Eventually.of_forall (fun
      | .finite _ => one_mem _
      | .infinite _ => zero_mem _)⟩

/-- Pure archimedean positive scalar (argument in log coordinates). -/
def oo (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℝ) : GL ι (Adele ℚ) :=
  GeneralLinearGroup.scalar ι (Idele.archScalar ℚ (logEquiv.symm (.ofAdd r)))

end Rep

namespace FieldSetup

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
local notation "mg" => GeneralLinearGroup.map

/-- Static basis at the finite places, trivial at infinity.
By default the shear encoding principal level of modulus `S.conductor`. -/
def shear : GL S.Main (Adele ℚ) :=
  S.tilt.elim
    (Rep.shearBy _ (Rep.finiteOne * algebraMap ℚ _ (S.conductor : ℚ)⁻¹))
    (fun B => B.gauge)

/-- The same input interpreted over the splitter, one factor per embedding. -/
def splitAdele (h : MGL S.n (Adele F)) : S.Rows (Adele S.E) :=
  fun σ ↦ mg (Adele.map σ.toRingHom) h

def IsW (ρ : MGL S.n (Adele F) →ₜ* GL S.Main (Adele ℚ)) : Prop :=
  ∀ h, mg (Adele.map (algebraMap ℚ S.E)) (ρ h) =
    (mg (algebraMap S.E _) S.B)⁻¹ *
      S.splitW (S.splitAdele h, S.splitAdele h) * mg (algebraMap S.E _) S.B

open Classical in
/-- Restriction of the standard, dual and two trivial representations in the integral basis. -/
def W : MGL S.n (Adele F) →ₜ* GL S.Main (Adele ℚ) :=
  if h : ∃ ρ, S.IsW ρ then h.choose else 1

/-- Adelic period (used for all paths, and for absolute-time presentations). Here
`c` and `r` are additive: `c` controls archimedean adjustment in log-determinant
coordinates **before applying W**; `r` controls an overall scalar adjustment. -/
def absAdele (h : MGL S.n (Adele F)) (c r : ℝ) : GL S.Main (Adele ℚ) :=
  Rep.oo _ r * S.W (MGL.split _ _ (.ofAdd c) * h) * S.shear

end FieldSetup
end OAI.NumberTheory.Langlands.LatticeModifications
