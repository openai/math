module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.LocalCoupling
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.JointExistence
public import OAI.NumberTheory.Transcendence.Schanuel.Places.OrbitHull
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Ultralimit
import OAI.NumberTheory.Transcendence.Arith.Local.Place
import OAI.NumberTheory.Transcendence.Schanuel.Places.Dilation
import OAI.NumberTheory.Transcendence.Schanuel.Places.Invariance
import all OAI.NumberTheory.Transcendence.Schanuel.Places.Global
import all OAI.NumberTheory.Transcendence.Schanuel.Places.Feasibility
import all OAI.NumberTheory.Transcendence.Schanuel.Places.Existence

/-!
# Global profiles at archimedean and p-adic places

A generic profile extends compatibility from algebraic values to the
whole field at archimedean and p-adic places. Adjusting the law first
at the archimedean places gives a coupling for this profile.

The argument uses the orbit hull and global profile results in `Schanuel.Places`.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places Coupling Filter Topology

variable {p : ℕ} [Fact p.Prime] {X : Type} {v w : Profile}

section
variable [Finite X]

theorem dense_hullₚ (σ : ProductFormula.PadicAlgEquiv p) (x : X → ℂ) :
    σ ∘ x ∈ closure ((fun y => σ ∘ y) '' {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha}) := by
  let S := {y | y ∈ hull x ∧ ∀ i, y i ∈ alpha}
  have hac : x ∈ closure S := by
    rw [← Set.image_id (s := S)]
    exact dense_hull 1 x
  have hx := closure_minimal Submodule.subset_span
    (Submodule.span ℂ S).closed_of_finiteDimensional hac
  suffices ∀ y ∈ Submodule.span ℂ S, σ ∘ y ∈ closure ((fun y => σ ∘ y) '' S) from this x hx
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z h => exact subset_closure ⟨z,h,rfl⟩
  | zero => exact subset_closure ⟨0,⟨(hull x).zero_mem,fun _ => alpha.zero_mem⟩,rfl⟩
  | add y z _ _ ih jh =>
      rw [show σ ∘ (y + z) = σ ∘ y + σ ∘ z from funext fun _ => map_add σ _ _]
      refine map_mem_closure₂ continuous_add ih jh ?_
      rintro _ ⟨v,⟨hv,hv'⟩,rfl⟩ _ ⟨w,⟨hw,hw'⟩,rfl⟩
      exact ⟨v+w,⟨(hull x).add_mem hv hw,fun i => alpha.add_mem (hv' i) (hw' i)⟩,
        funext fun _ => map_add σ _ _⟩
  | smul a y _ ih =>
      rw [show σ ∘ (a • y) = σ a • (σ ∘ y) from funext fun _ => map_mul σ _ _]
      have hd := Arith.Local.denseRange_qbar_cp
        (σ.toAlgHom.toRingHom.comp (algebraMap qbar ℂ))
      refine map_mem_closure₂ continuous_smul (hd _) ih ?_
      rintro _ ⟨b,rfl⟩ _ ⟨v,⟨hv,hv'⟩,rfl⟩
      exact ⟨b.val • v, ⟨(hull x).smul_mem _ hv,
        fun i => alpha.mul_mem b.property (hv' i)⟩, funext fun _ => map_mul σ _ _⟩

end

lemma map_pow_tensorₚ (σ : ProductFormula.PadicAlgEquiv p) (x : X → ℂ) (n : ℕ) :
    σ ∘ tpow x n = tpow (σ ∘ x) n := by
  ext
  simp

section
variable {σ : ProductFormula.PadicAlgEquiv p} {P : NonarchimedeanPrice ℂ_[p] 1} [Fintype X]

lemma eval_boundₚ [Nonempty X] (h : Generic w v) (hp : AdmissiblePadicPrice P w σ)
    (L : Layout Plane X) (x : X → ℂ) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * vectorSupNorm (σ ∘ x) := by
  refine ge_of_tendsto ((tendsto_id'.mpr
    (nhdsWithin_le_nhds (s := Set.Ioi (v.ρ L x)))).mul_const _) ?_

  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨n,pos,bound⟩ := h.pay L x ha
  have hn : 0 ≤ a := le_of_lt ((v.nonneg ..).trans_lt ha)
  change _ ≤ a * _
  apply le_of_pow_le_pow_left₀ pos.ne' (mul_nonneg hn (vectorSupNorm_nonneg _))
  rw [← P.pow, mul_pow, ← vectorSupNorm_tpow, ← map_pow_tensorₚ]
  have hc : IsClosed {y | P.ρ (L.pow n) y ≤ a ^ n * vectorSupNorm y} :=
    isClosed_le (P.continuous _) (by fun_prop)
  refine closure_minimal ?_ hc (dense_hullₚ σ (tpow x n))
  rintro _ ⟨y,⟨hy,hya⟩, rfl⟩
  refine (hp.upper _ hya).trans ?_
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (bound y hy) (vectorSupNorm_nonneg _)

end

lemma generic_arch_global (hw : Seed w) (h : Generic w v) : Global v := by
  have e {P} {σ} : AdmissiblePrice P v σ ↔ AdmissiblePrice P w σ := by
    constructor
    · intro hp
      exact ⟨fun L x hx => by rw [← h.agree L hx]; exact hp.upper L hx,
        fun L R M hM _ hop y => by
          rw [← h.agree _ (x := vec M) (fun _ => hM _ _)]
          exact hp.kernel L R hM hop y⟩
    · intro hp
      exact ⟨fun L x hx => by rw [h.agree L hx]; exact hp.upper L hx,
        fun L R M hM _ hop y => by
          rw [h.agree _ (x := vec M) (fun _ => hM _ _)]
          exact hp.kernel L R hM hop y⟩
  refine ⟨⟨h.toTightConic, fun σ => by simpa only [e] using hw.prices σ, ?_⟩,
    fun hp => ⟨?_,?_⟩, h.invariant⟩
  · intro X _ _ L L' r m x hx ints
    have alg i := integral_mem (ints i)
    obtain ⟨σ,P,hP,p⟩ := hw.weak m hx ints
    exact ⟨σ,P,e.mpr hP, by simpa [due,ice,h.agree _ alg] using p⟩
  · intro X _ _ L x _
    rw [Real.rpow_one]
    exact eval_bound h (e.mp hp) L x
  · intro X Y _ _ _ _ L R M _ b hop y
    rw [Real.rpow_one]
    exact kernel_bound L R h (e.mp hp) hop y

public structure GlobalPadicProfile (p : ℕ) [Fact p.Prime] (v : Profile) : Prop extends PadicProfilePrices p v where
  extend {P} {σ : ProductFormula.PadicAlgEquiv p} : AdmissiblePadicPrice P v σ → LocalProfileBound P v σ ⊤
  invariant {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x)
    {σ : Arch} : Fix σ → v.ρ L (σ ∘ x) = v.ρ L x

lemma generic_p_global (hw : PadicProfilePrices p w) (h : Generic w v) : GlobalPadicProfile p v := by
  have e {P} {σ : ProductFormula.PadicAlgEquiv p} : AdmissiblePadicPrice P v σ ↔ AdmissiblePadicPrice P w σ := by
    constructor
    · intro hp
      exact ⟨fun L x hx => by rw [← h.agree L hx]; exact hp.upper L hx⟩
    · intro hp
      exact ⟨fun L x hx => by rw [h.agree L hx]; exact hp.upper L hx⟩
  refine ⟨⟨h.toTightConic, fun σ => by simpa only [e] using hw.prices σ, ?_⟩,
    fun hp => ⟨?_⟩, h.invariant⟩
  · intro X _ _ L L' r m x hx ints
    have alg i := integral_mem (ints i)
    obtain ⟨σ,P,τ,hP,pays⟩ := hw.weak m hx ints
    exact ⟨σ,P,τ,e.mpr hP, by simpa [due,ice,h.agree _ alg] using pays⟩
  · intro X _ _ L x _
    rw [Real.rpow_one]
    exact eval_boundₚ h (e.mp hp) L x

variable [Arith.TransferLaws]

lemma arch_adjust (hv' : Global v) :
    ProductFormula.Adjustable (fun μ : ProductFormula.Law p => Places.Source v μ.toLaw) := by
  intro μ
  have hv := hv'.toTightConic
  obtain ⟨M,h1,pos,stat⟩ := stationary_extension (fun s : Sample v 1 => Place.arch s.σ)
    (Ok μ.toLaw v) Ok.positive Ok.add Ok.bound (Ok.consistent (Coupling.clear hv' μ.toLaw))
    (shift hv) (fun _ _ => rfl) (shift_shift hv) (Ok.stable hv)
  change M (fun _ => 1) = 1 at h1
  have const (c : ℝ) : M (fun _ => c) = c := by
    simpa [h1] using mean_const_mul M c (fun _ => 1)
  have nn {f} (hf : SampleLogBounded f) (h : ∀ s, 0 ≤ f s) : 0 ≤ M f :=
    pos hf (Ok.positive h)
  let push := M.comp (LinearMap.funLeft ℝ ℝ Sample.σ)
  have proj {f} (hf : Cyl f) : push f = μ.arch f := by
    have ge {g} (hg : Cyl g) : μ.arch g ≤ push g := by
      change _ ≤ M (fun s => g s.σ)
      rw [← const (μ.arch g), ← sub_nonneg, ← mean_sub]
      exact pos ((hg.light.comp _).sub (SampleLogBounded.const _)) (Ok.via hg (fun _ => le_rfl))
    refine (ge hf).antisymm' ?_
    simpa only [mean_neg, neg_le_neg_iff] using ge hf.neg
  let ν : ProductFormula.Law p := { μ with
    arch := push
    arch_nonneg := fun {_} hf h => nn (hf.comp _) (fun _ => h _)
    arch_one := h1
    prod := fun x => by rw [proj (.log _)]; exact μ.prod x }
  refine ⟨ν, ?_, ?_, ?_⟩
  · refine source hv {
      arch := M
      nonneg := nn
      project := fun _ => rfl
      bridge := ?_
      slide := shift hv
      slide_σ := fun _ _ => rfl
      slide_ρ := fun z s _ _ _ L x => s.P.translate_ρ z L x
      stationary := stat }
    intro X _ _ L L' r h x hx
    let t : Ticket := ⟨X, L, L', r, h, x, hx⟩
    rw [one_mul, ← sub_le_iff_le_add]
    change t.hurdle μ.toLaw v ≤ _
    rw [← const (t.hurdle μ.toLaw v), ← sub_nonneg, ← mean_sub]
    exact pos ((SampleLogBounded.price ..).sub (SampleLogBounded.const _)) (Ok.ticket t)
  · ext x
    exact congrArg₂ (· + ·) (proj ((Cyl.log x).max (.const 0))) rfl
  · exact fun _ _ _ _ => rfl

public theorem exists_globalPadicProfile (seed : JointArchimedeanPadicPrices) (p : ℕ) [Fact p.Prime] :
    ∃ v, GlobalPadicProfile p v ∧ ProductFormula.Adjustable (fun μ : ProductFormula.Law p => Places.Source v μ.toLaw) := by
  obtain ⟨w,ha,hp⟩ := seed p
  obtain ⟨v,h⟩ := generic ha.toTightConic
  exact ⟨v, generic_p_global hp h, arch_adjust (generic_arch_global ha h)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
