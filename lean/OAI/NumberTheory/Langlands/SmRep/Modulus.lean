module

public import OAI.NumberTheory.Langlands.ModularCharacter
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Modular character as a complex character

For compact induction along `f : H → G`, sections transforming according to
the *relative module* (modulus of H divided by that of G) are densities.
The modulus convention here and throughout is Mathlib's: δ(g) is the scaling
when right multiplication by g pushes left Haar forward.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open MeasureTheory.Measure

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

variable (G) in
def modulus : G →ₜ* ℂˣ where
  toFun g := Units.mk0 ((modularCharacter g : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (modularCharacter_pos g)).ne')
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_modularCharacter)

lemma modulus_apply (g : G) :
    (modulus G g : ℂ) = ((modularCharacter g : ℝ) : ℂ) := rfl

lemma modulus_of_compact {K : Subgroup G} (hK : IsCompact (K : Set G)) {g : G}
    (hg : g ∈ K) : modulus G g = 1 :=
  Units.ext (by simp [modulus_apply, modularCharacter_of_compact K hK hg])

lemma modulus_eq_one [Unimodular G] : modulus G = 1 := by
  ext g
  simp [modulus_apply]

variable [IsTopologicalGroup H] [LocallyCompactSpace H]

lemma modulus_equiv [SecondCountableTopology G] [T2Space G]
    (e : G ≃ₜ* H) (g : G) :
    modulus H (e g) = modulus G g := Units.ext <| by
  rw [modulus_apply, modulus_apply, modularCharacter_equiv]

lemma modulus_prod [SecondCountableTopology G] [T2Space G]
    [SecondCountableTopology H] [T2Space H] (x : G × H) :
    modulus (G × H) x = modulus G x.1 * modulus H x.2 := Units.ext <| by
  simp [modulus_apply, modularCharacter_prod]

def relMod (f : H →ₜ* G) : H →ₜ* ℂˣ := modulus H / (modulus G).comp f

variable (f : H →ₜ* G)

lemma relMod_apply (h : H) :
    relMod f h = modulus H h / modulus G (f h) := rfl

lemma coe_relMod (h : H) :
    (relMod f h : ℂ) =
      (((modularCharacter h : ℝ) / (modularCharacter (f h) : ℝ) : ℝ) : ℂ) := by
  rw [relMod_apply, Units.val_div_eq_div_val, modulus_apply, modulus_apply, Complex.ofReal_div]

lemma relMod_pos (h : H) : 0 < (relMod f h : ℂ).re := by
  rw [coe_relMod, Complex.ofReal_re]
  exact div_pos (NNReal.coe_pos.mpr (modularCharacter_pos h))
    (NNReal.coe_pos.mpr (modularCharacter_pos (f h)))

lemma relMod_im (h : H) : (relMod f h : ℂ).im = 0 := by
  rw [coe_relMod, Complex.ofReal_im]

lemma relMod_of_compact {J : Subgroup H} (hJ : IsCompact (J : Set H)) {h : H}
    (hh : h ∈ J) : relMod f h = 1 := by
  have hc : IsCompact (J.map f.toMonoidHom : Set G) := hJ.image f.continuous
  have hm : f h ∈ J.map f.toMonoidHom := ⟨_, hh, rfl⟩
  rw [relMod_apply, modulus_of_compact hJ hh, modulus_of_compact hc hm, div_one]

lemma relMod_unimodular [Unimodular G] : relMod f = modulus H := by
  refine ContinuousMonoidHom.ext fun h => ?_
  rw [relMod_apply, modulus_eq_one (G := G)]
  exact div_one _

lemma relMod_comp {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [LocallyCompactSpace L] (i : L →ₜ* H) :
    relMod (f.comp i) = relMod i * (relMod f).comp i := by
  refine ContinuousMonoidHom.ext fun x => ?_
  exact (div_mul_div_cancel _ _ _).symm

end OAI.NumberTheory.Langlands.SmRep
