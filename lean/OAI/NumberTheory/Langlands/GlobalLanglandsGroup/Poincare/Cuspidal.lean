module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.LocalTest
public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.BZCuspidality

/-!
# Cuspidality from a single local component

For the Poincaré series arguments. We use the same idea for a supercuspidal
component or for an isolating character of an auxiliary subgroup:
vanishing of Jacquet coinvariants forces a vanishing invariant linear form,
without needing to unfold the Poincaré series.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

section Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

/-- Unipotent period. -/
def radPeriod (φ : G → ℂ) (g : G) : ℂ :=
  ∫ u : s.unipotent (Adele F), φ ((u : G) * g) ∂s.unipotentDHaar F

structure RadPeriodLaws (F : Type) [Field F] [NumberField F] : Prop where
  finite : IsFiniteMeasure (s.unipotentDHaar F)
  right {φ : MGL n (Adele F) → ℂ} (hc : Continuous φ)
      (hr : ∀ a x, φ (MGL.rat a * x) = φ x) (u) (hu : u ∈ s.unipotent (Adele F)) (g) :
    radPeriod s φ (u * g) = radPeriod s φ g

lemma unipotent_conj_single (v : Place F) (u) (g : G)
    (hu : MGL.eval v g * u * (MGL.eval v g)⁻¹ ∈ s.unipotent v.Comp) :
    g * MGL.single v u * g⁻¹ ∈ s.unipotent (Adele F) := by
  rw [s.mem_unipotent] at hu ⊢
  intro i j h
  refine DFunLike.ext _ _ fun w ↦ ?_
  change (MGL.eval w (g * MGL.single v u * g⁻¹)).val i j =
    (MGL.eval w (1 : G)).val i j
  rw [map_mul, map_mul, map_inv, map_one]
  by_cases e : w = v
  · subst w
    rw [MGL.eval_single]
    exact hu h
  · rw [MGL.eval_single_of_ne e, mul_one, mul_inv_cancel]

lemma radPeriod_single (hp : RadPeriodLaws s F) {φ : G → ℂ} (hc : Continuous φ)
    (hr : ∀ a x, φ (MGL.rat a * x) = φ x) (v : Place F) (u) (g : G)
    (hu : MGL.eval v g * u * (MGL.eval v g)⁻¹ ∈ s.unipotent v.Comp) :
    radPeriod s φ (g * MGL.single v u) = radPeriod s φ g := by
  simpa only [inv_mul_cancel_right] using
    hp.right hc hr _ (unipotent_conj_single s v u g hu) g

end Blocks

/-- Unipotent Haar facts for this argument. -/
def RadLaws (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {n : ℕ} {a b} (h : a + b = n), 0 < a → 0 < b →
    RadPeriodLaws (Blocks.bin a b h) F

lemma InFamily.isCuspidal (hp : RadLaws F)
    {T : Finset (FinPlace F)} {χ : HeckeChar F} {v : FinPlace F}
    {σ : SmRep (MGL n v.Comp)} {φ : G → ℂ}
    (hfam : InFamily T χ v σ φ) (hc : BZ.Cuspidal σ) : MGL.IsCuspidal φ := by
  obtain ⟨f, hf, hright, z, rfl⟩ := hfam
  intro a b h ha hb g
  let s := Blocks.bin a b h
  have hper : RadPeriodLaws s F := hp h ha hb
  have := hper.finite
  have hint (z) : Integrable (fun u : s.unipotent (Adele F) ↦ f z ((u : G)*g))
      (s.unipotentDHaar F) := by
    obtain ⟨C, hC⟩ := (hf z).bdd
    exact .of_bound ((hf z).cont.comp
      (continuous_subtype_val.mul continuous_const)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun _ ↦ hC _)
  let L : σ →ₗ[ℂ] ℂ := {
    toFun z := radPeriod s (f z) g
    map_add' x y := by
      rw [map_add]
      exact integral_add (hint x) (hint y)
    map_smul' c z := by
      simp only [map_smul, radPeriod, Pi.smul_apply, integral_smul, RingHom.id_apply]
  }
  let k := MGL.eval v.toPlace g
  have hzero : L.comp (σ.ρ k⁻¹) = 0 := by
    refine hc a b h ha hb _ fun u hu x ↦ ?_
    change radPeriod s (f (σ.ρ k⁻¹ (σ.ρ u x))) g =
      radPeriod s (f (σ.ρ k⁻¹ x)) g
    let i := k⁻¹ * u * k
    have hi : k * i * k⁻¹ ∈ s.unipotent v.Comp := by simpa [i, mul_assoc] using hu
    rw [← SmRep.ρ_mul, show k⁻¹ * u = i * k⁻¹ by simp [i], SmRep.ρ_mul]
    exact (show radPeriod s _ g = radPeriod s (f (σ.ρ k⁻¹ x)) (g * MGL.single v.toPlace i)
      from by simp only [radPeriod, hright, mul_assoc]).trans
      (radPeriod_single s hper (hf _).cont (hf _).rat _ _ _ hi)
  have hz : L (σ.ρ k⁻¹ (σ.ρ k z)) = 0 := DFunLike.congr_fun hzero (σ.ρ k z)
  rw [← SmRep.ρ_mul, inv_mul_cancel, SmRep.ρ_one] at hz
  exact hz

/-- Instead of an equivariant family, a single vector that transforms
nontrivially in all required unipotent directions also suffices. -/
lemma isCuspidal_of_type (hp : RadLaws F)
    {φ : G → ℂ} (hc : Continuous φ)
    (hr : ∀ a x, φ (MGL.rat a * x) = φ x) (v : Place F)
    (ht : ∀ a b (h : a + b = n), 0 < a → 0 < b → ∀ g : MGL n v.Comp,
      ∃ x, g*x*g⁻¹ ∈ (Blocks.bin a b h).unipotent v.Comp ∧
        ∃ z ≠ (1 : ℂ), ∀ y, φ (y * MGL.single v x) = z * φ y) :
    MGL.IsCuspidal φ := by
  intro a b h ha hb g
  obtain ⟨x, hx, z, hz, hxz⟩ := ht a b h ha hb (MGL.eval v g)
  let s := Blocks.bin a b h
  have e := radPeriod_single s (hp h ha hb) hc hr v x g hx
  simp only [radPeriod, ← mul_assoc, hxz, integral_const_mul] at e
  by_contra hne
  exact hz (mul_right_cancel₀ hne (e.trans (one_mul _).symm))

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
