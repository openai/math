module

public import OAI.NumberTheory.Langlands.AddCharacter.GlobalFourier
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.Poisson
import OAI.MeasureTheory.Langlands.LatticeDomain.StrictDomain
import OAI.NumberTheory.Langlands.AdeleStrongApproximation

/-!
# Adelic Poisson up to covolume
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open _root_.MeasureTheory

namespace Adele

open MeasureTheory.Langlands

variable (K)

/-- Precompact measurable strict fundamental domain. -/
structure StrictDomain (D : Set (Adele K)) : Prop where
  measurableSet : MeasurableSet D
  compact : IsCompact (closure D)
  unique (x : Adele K) : ∃! a, algebraMap K (Adele K) a + x ∈ D

theorem exists_strictDomain : ∃ D, StrictDomain K D := by
  obtain ⟨D, hm, hc, hu⟩ := LatticeDomain.exists_strict_domain (lattice K)
  refine ⟨D, hm, hc, fun x => ?_⟩
  obtain ⟨⟨y, hy⟩, h, u⟩ := hu x
  obtain ⟨a, rfl⟩ := hy
  refine ⟨a, h, fun b hb => (algebraMap K (Adele K)).injective ?_⟩
  exact congrArg Subtype.val (u ⟨_, ⟨b, rfl⟩⟩ hb)

end Adele

open Adele

namespace AddCharacter.IsGlobal

variable {ψ : AddCharacter (Adele K)} (hψ : ψ.IsGlobal)
  {ι : Type*} [Fintype ι]

private def wave (ψ : AddCharacter (Adele K)) (a : ι → K) :
    AddCharacter (ι → Adele K) :=
  AddCharacter.mk (fun x => ψ (x ⬝ᵥ (algebraMap K _ ∘ a)))
    (by simp [add_dotProduct]) (by fun_prop)

include hψ

private theorem family : Poisson.IsFamily (latticePi K ι) (wave ψ) := by
  classical
  refine ⟨fun a b => AddCharacter.ext (fun x => ?_), fun a b hab => ?_, fun x => ?_⟩
  · simp [wave, show algebraMap K (Adele K) ∘ (a + b) =
      algebraMap K _ ∘ a + algebraMap K _ ∘ b by ext : 1; simp,
      dotProduct_add]
  · funext i
    apply (algebraMap K (Adele K)).injective
    apply hψ.scale_injective
    refine AddCharacter.ext fun x => ?_
    have := DFunLike.congr_fun hab (Pi.single i x)
    simpa [wave, single_dotProduct, mul_comm x] using this
  · constructor
    · intro h
      refine (mem_latticePi_iff ..).mpr fun i => hψ.annihilator (fun a => ?_)
      have he : algebraMap K (Adele K) ∘ Pi.single i a = Pi.single i (algebraMap K _ a) := by
        funext j
        by_cases h : j = i <;> simp [h]
      simpa [wave, he, dotProduct_single] using h (Pi.single i a)
    · intro hx b
      obtain ⟨a, rfl⟩ := (mem_latticePi ..).mp hx
      have h := hψ.2 (a ⬝ᵥ b)
      simpa [wave, dotProduct] using h

local notation "diag" => algebraMap K (Adele K)
local notation "ν" => Adele.haar K

theorem poisson_aux {D} (hd : StrictDomain K D)
    {f : (ι → Adele K) → ℂ} (hc : Continuous f)
    (hi : Integrable f (Measure.pi (fun _ => ν)))
    (cp : Continuous (fun x => ∑' a : ι → K, f ((diag ∘ a) + x)))
    (hs : Summable (fun a => ψ.fourierGlobalVec f (diag ∘ a))) :
    (((ν).real D : ℂ) ^ Fintype.card ι) * (∑' a, f (diag ∘ a)) =
      ∑' a, ψ.fourierGlobalVec f (diag ∘ a) := by
  let E := Set.univ.pi (fun _ : ι => D)
  have hE : MeasurableSet E := MeasurableSet.univ_pi (fun _ => hd.measurableSet)
  have hu (x : ι → Adele K) : ∃! a : latticePi K ι, a +ᵥ x ∈ E := by
    choose a ha hh using (fun i => hd.unique (x i))
    refine ⟨⟨diag ∘ a, (mem_latticePi ..).mpr ⟨a, rfl⟩⟩, fun i _ => ha i, ?_⟩
    rintro ⟨b, hb⟩ hb'
    obtain ⟨b, rfl⟩ := (mem_latticePi ..).mp hb
    exact Subtype.ext (funext fun i => congrArg diag (hh i _ (hb' i trivial)))
  have hE' : IsCompact (closure E) := by
    rw [closure_pi_set]
    exact isCompact_univ_pi fun _ => hd.compact
  have := countable_numberField K
  have := (latticePiEquiv K ι).surjective.countable
  have tsum (g : (ι → Adele K) → ℂ) :
      ∑' a : latticePi K ι, g a = ∑' a, g (diag ∘ a) := by
    rw [← (latticePiEquiv K ι).toEquiv.tsum_eq]
    simp
  have cp' : Continuous (fun x => ∑' a : latticePi K ι, f (a + x)) := by
    simp_rw [fun x => tsum (fun y => f (y + x))]
    exact cp
  have h := (family hψ).poisson (.mk' hE.nullMeasurableSet hu) hE' hc hi cp' hs (fun _ => rfl)
  rw [tsum] at h
  simpa [measureReal_def, E] using h

variable [Unique ι]

theorem volume_aux {D} (hd : StrictDomain K D)
    {f g : (ι → Adele K) → ℂ} (hfg : ψ.fourierGlobalVec f = g)
    (hgf : ψ.fourierGlobalVec g = fun x => f (-x))
    (hc : Continuous f) (hc' : Continuous g)
    (hi : Integrable f (Measure.pi (fun _ => ν)))
    (hi' : Integrable g (Measure.pi (fun _ => ν)))
    (cp : Continuous (fun x => ∑' a : ι → K, f ((diag ∘ a) + x)))
    (cp' : Continuous (fun x => ∑' a : ι → K, g ((diag ∘ a) + x)))
    (hs : Summable (fun a => f (diag ∘ a)))
    (hs' : Summable (fun a => g (diag ∘ a)))
    (hne : ∑' a, f (diag ∘ a) ≠ 0) :
    ν D = 1 := by
  let e := Equiv.neg (ι → K)
  have efg (a) : ψ.fourierGlobalVec g (diag ∘ a) = f (diag ∘ e a) := by
    rw [hgf]
    exact congrArg f (funext fun i => (map_neg diag (a i)).symm)
  have h := poisson_aux hψ hd hc hi cp (hfg.symm ▸ hs')
  have hs'' : Summable (fun a => ψ.fourierGlobalVec g (diag ∘ a)) :=
    (hs.comp_injective e.injective).congr (fun a => (efg a).symm)
  have h' := poisson_aux hψ hd hc' hi' cp' hs''
  rw [Fintype.card_unique, pow_one, hfg] at h

  simp only [Fintype.card_unique, pow_one, efg] at h'
  rw [e.tsum_eq (fun a => f (diag ∘ a)), ← h, ← mul_assoc, ← sq] at h'
  have : ((ν).real D : ℂ)^2 = 1 := mul_right_cancel₀ hne (h'.trans (one_mul _).symm)
  have h2 : (ν).real D ^ 2 = 1 := by exact_mod_cast this
  have h1 := congrArg Real.sqrt h2
  rw [Real.sqrt_sq measureReal_nonneg, Real.sqrt_one] at h1
  have hlt : ν D < ⊤ := (measure_mono subset_closure).trans_lt hd.compact.measure_lt_top
  rw [← ENNReal.ofReal_toReal hlt.ne]
  change ENNReal.ofReal ((ν).real D) = _
  rw [h1, ENNReal.ofReal_one]

end AddCharacter.IsGlobal
end OAI.NumberTheory.Langlands
