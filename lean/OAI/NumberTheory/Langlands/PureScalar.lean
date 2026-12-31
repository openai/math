module

public import OAI.NumberTheory.Langlands.PureSB
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
import OAI.NumberTheory.Langlands.AdeleFourierBasic
import OAI.NumberTheory.Langlands.UltraSB
import OAI.NumberTheory.Langlands.AdeleDiscrete

/-!
# Scalar pure tensors: bump and vector bridge
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open Adele

section

variable {ι : Type*} [Unique ι] (i : ι)

theorem isLocalSB_eval_unique {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {f : G → ℂ} :
    IsLocalSB (fun x : ι → G => f (x i)) ↔ IsLocalSB f := by
  let e : (ι → G) ≃ₜ+ G :=
    { toFun := fun x => x i
      invFun := fun y _ => y
      left_inv := fun x => funext fun j => congrArg x (Subsingleton.elim i j)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      continuous_toFun := continuous_apply i
      continuous_invFun := continuous_pi fun _ => continuous_id }
  exact IsLocalSB.comp_iff e

theorem AddCharacter.fourierVec_unique [Fintype ι]
    {k : Type} [NontriviallyNormedField k] [LocalFld k] [MeasurableSpace k] [BorelSpace k]
    (ψ : AddCharacter k) (f : k → ℂ) :
    ψ.fourierVec (fun x => f (x i)) = fun y => ψ.fourier f (y i) := by
  simpa [Fintype.prod_unique, show default = i from Subsingleton.elim ..]
    using ψ.fourierVec_prod (ι := ι) (fun _ => f)

variable {f : (v : Place K) → v.Comp → ℂ}

theorem IsPureScalarSB.eval_unique (hf : IsPureScalarSB f) :
    IsPureSB (fun v (x : ι → v.Comp) => f v (x i)) := by
  classical
  refine ⟨fun v => (isLocalSB_eval_unique i).mpr (hf.isLocalSB v), ?_⟩
  filter_upwards [hf.standard] with v hv
  funext x
  rw [hv]
  have h : (∀ j, x j ∈ v.ring) ↔ x i ∈ v.ring :=
    ⟨fun h => h i, fun h j => by rwa [Subsingleton.elim j i]⟩
  simp [Set.indicator, h]

theorem isPureScalarSB_of_eval_unique
    (h : IsPureSB (fun v (x : ι → v.Comp) => f v (x i))) :
    IsPureScalarSB f := by
  classical
  constructor
  · intro v
    exact (isLocalSB_eval_unique i).mp (h.isLocalSB v)
  · filter_upwards [h.standard] with v hv
    funext x
    simpa [Set.indicator] using congrFun hv (fun _ => x)

end

theorem exists_pureScalar_support {s : Set (Adele K)} {x} (hs : s ∈ 𝓝 x) :
    ∃ f, IsPureScalarSB f ∧ tensorScalar f x = 1 ∧ Function.support (tensorScalar f) ⊆ s := by
  obtain ⟨V, hV, hx, he, sub⟩ := RestrictedProduct.exists_box Place.isOpen_ring hs
  have loc (v : Place K) : ∃ g : v.Comp → ℂ, IsLocalSB g ∧ g (x v) = 1 ∧
      Function.support g ⊆ V v ∧
      (V v = v.ring → IsCompact (V v) → g = (V v).indicator 1) := by
    by_cases h : V v = v.ring ∧ IsCompact (V v)
    · exact ⟨_, IsLocalSB.indicator (hV v) h.2 1,
        Set.indicator_of_mem (hx _) _, Set.support_indicator_subset,
        fun _ _ => rfl⟩
    · obtain ⟨g, h₁, h₂, h₃⟩ := exists_isLocalSB_support ((hV v).mem_nhds (hx v))
      exact ⟨_, h₁, h₂, h₃, fun h' h'' => (h ⟨h', h''⟩).elim⟩
  choose f hsb hone hsupp hstd using loc
  refine ⟨f, ⟨hsb, ?_⟩, by simp [tensorScalar, hone], ?_⟩
  · filter_upwards [he, Place.eventually_isCompact_ring] with v hv hc
    rw [← hv]
    exact hstd v hv (hv.symm ▸ hc)
  · intro y hy
    exact sub fun v => hsupp v (fun hn => hy (tprod_of_exists_eq_zero ⟨v, hn⟩))

theorem exists_tensor_theta_one (K : Type) [Field K] [NumberField K] (ι : Type*) [Unique ι] :
    ∃ f : (v : Place K) → (ι → v.Comp) → ℂ, IsPureSB f ∧
      (∑' a : ι → K, tensor f (algebraMap K _ ∘ a)) = 1 := by
  obtain ⟨s, ho, hs⟩ := isOpen_induced_iff.mp (isOpen_discrete ({0} : Set (lattice K)))
  have hz : (0 : lattice K) ∈ Subtype.val ⁻¹' s := by rw [hs]; rfl
  obtain ⟨f, hf, hone, hsupp⟩ := exists_pureScalar_support (ho.mem_nhds (x := 0) hz)
  refine ⟨_, hf.eval_unique (default : ι), ?_⟩
  change ∑' a : ι → K, tensorScalar f (algebraMap K _ (a default)) = 1
  rw [tsum_eq_single 0]
  · simp [hone]
  intro a ha
  by_contra hn
  apply ha
  have h : (⟨_, a default, rfl⟩ : lattice K) ∈ Subtype.val ⁻¹' s := hsupp hn
  rw [hs, Set.mem_singleton_iff] at h
  funext i
  rw [Subsingleton.elim i default]
  exact (map_eq_zero (algebraMap K (Adele K))).mp (congrArg Subtype.val h)

end OAI.NumberTheory.Langlands
