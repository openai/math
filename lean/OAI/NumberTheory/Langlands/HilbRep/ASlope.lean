module

public import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
public import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete

/-!
# Slope limit of derived actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open _root_.MeasureTheory Filter Topology
open MGL LieAlg

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F

variable (π : HilbRep (MGL n (Adele F)))

lemma tendsto_adρ (X : LieAlg A) (v : π.ASmooth) :
    Tendsto (fun t : ℝ => t⁻¹ • (π.aρ (ofArch (exp (t • X))) v - v))
      (𝓝[≠] 0) (𝓝 (π.adρ X v)) := by
  rw [tendsto_subtype_rng, val_adρ]
  simpa only [Submodule.coe_smul_of_tower, Submodule.coe_sub, val_aρ_ofArch]
    using π.arch.tendsto_dρ X v.val


variable {m : ℕ}

/-- Derived action preserving levels. -/
def adρLevel (X : LieAlg A) : π.aLevel m →L[ℂ] π.aLevel m :=
  (π.adρ X).restrict (fun _ hv => π.adρ_mem X hv)

/-- Archimedean action preserving levels. -/
def archLevel (a : A) : π.aLevel m →L[ℂ] π.aLevel m :=
  (π.aρ (ofArch a)).restrict (fun _ hv => π.aρ_ofArch_mem a hv)

@[simp] lemma val_adρLevel (X) (v : π.aLevel m) :
    (π.adρLevel X v).val = π.adρ X v.val := rfl

@[simp] lemma val_archLevel (a) (v : π.aLevel m) :
    (π.archLevel a v).val = π.aρ (ofArch a) v.val := rfl

lemma tendsto_adρLevel (X : LieAlg A) (v : π.aLevel m) :
    Tendsto (fun t : ℝ => t⁻¹ • (π.archLevel (exp (t • X)) v - v))
      (𝓝[≠] 0) (𝓝 (π.adρLevel X v)) :=
  tendsto_subtype_rng.mpr (π.tendsto_adρ X v.val)

end OAI.NumberTheory.Langlands.HilbRep
