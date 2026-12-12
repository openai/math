module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ConicProfile
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.SplitMeans
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ScalarExtension
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws

/-!
# Couplings for p-adic places

A positive mean on pairs of embeddings and local prices projects to the
p-adic marginal of a product-formula law. A bridge inequality compares
two layouts, charging the places away from p by their norms.

The setup adapts the complex coupling in `Schanuel.Places.ConicProfile`.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence

open Tensor Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Places

variable {p : ℕ} [Fact p.Prime] [UltrametricAbsoluteValue ℂ] {X : Type}

namespace PadicSchanuel.LocalWeights.LocalPriceExtension

open OAI.NumberTheory.Transcendence.PadicSchanuel

/-- Arithmetic field represented in the cloud field (via C_p). -/
def emb (u : LocalPriceExtension p) (σ : ProductFormula.PadicAlgEquiv p) : ℂ →+* ℂ :=
  u.ι.comp σ.toAlgHom.toRingHom

variable (u : LocalPriceExtension p) (σ : ProductFormula.PadicAlgEquiv p)

lemma emb_apply (x) : u.emb σ x = u.ι (σ x) := rfl

lemma norm_emb (x) : ν (u.emb σ x) = ‖σ x‖ := u.norm _

lemma eu_up [Fintype X] (x : X → ℂ_[p]) :
    vectorSupNorm (u.ι ∘ x) = vectorSupNorm x := by
  apply le_antisymm
  · exact vectorSupNorm_le (vectorSupNorm_nonneg _) (fun i => (u.norm _).le.trans (norm_le_vectorSupNorm x i))
  · exact vectorSupNorm_le (vectorSupNorm_nonneg _) (fun i => (u.norm _).ge.trans (norm_le_vectorSupNorm (u.ι ∘ x) i))

lemma lmax_eq [Fintype X] [Nonempty X] (x : X → ℂ) :
    (ProductFormula.padicPlace σ).lmax x = Real.log (vectorSupNorm (u.emb σ ∘ x)) := by
  refine congrArg Real.log (show (⨆ i, (ProductFormula.padicPlace σ).abv (x i)) = _ from ?_)
  apply le_antisymm
  · exact ciSup_le fun i => (u.norm_emb σ _).ge.trans (norm_le_vectorSupNorm (u.emb σ ∘ x) i)
  · obtain ⟨i, hi⟩ := exists_norm_eq_vectorSupNorm (u.emb σ ∘ x)
    rw [hi, Function.comp_apply, u.norm_emb]
    exact le_ciSup (f := fun i => (ProductFormula.padicPlace σ).abv (x i)) (Set.finite_range _).bddAbove i

end PadicSchanuel.LocalWeights.LocalPriceExtension

namespace PadicSchanuel.PlaceComparison

@[ext] structure PadicSample (u : LocalPriceExtension p) (v : Profile) (t : ℝ) where
  σ : ProductFormula.PadicAlgEquiv p
  P : NonarchimedeanPrice ℂ t
  friendly : LocalProfileBound P v (u.emb σ) ⊤

variable {u : LocalPriceExtension p} {v : Profile} {t : ℝ}

instance [Small.{0} (NonarchimedeanPrice ℂ t)] : Small.{0} (PadicSample u v t) :=
  small_of_injective (f := fun s => (s.σ, s.P))
    (fun _ _ h => PadicSample.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

abbrev PadicSample.π (s : PadicSample u v t) : ℂ →+* ℂ :=
  u.emb s.σ

abbrev PadicSampleLogBounded : (PadicSample u v t → ℝ) → Prop :=
  LogBoundedOn (fun s => ProductFormula.padicPlace s.σ)

structure PadicJointMean (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile) (t : ℝ) where
  paid : (PadicSample u v t → ℝ) →ₗ[ℝ] ℝ
  nonneg : ∀ {f}, PadicSampleLogBounded f → (∀ s, 0 ≤ f s) → 0 ≤ paid f
  project (f : ProductFormula.PadicAlgEquiv p → ℝ) : paid (fun s => f s.σ) = μ.paid f
  bridge {X : Type} [Fintype X] [Nonempty X] {L L' : Layout Plane X} {r : ℝ}
    (h : Move t L L' r) (x : X → ℂ) (hx : x ≠ 0) :
    2 * ice v L' x - ice v L x + r ≤
      paid (fun s => s.P.log L (s.π ∘ x)) +
        t * (μ.arch (fun σ => Real.log (eu (σ ∘ x))) +
          μ.unpaid (fun w => (ProductFormula.awayPlace w).lmax x))

def HasLocalCouplings (u : LocalPriceExtension p) (v : Profile) (μ : ProductFormula.Law p) : Prop :=
  Places.Source v μ.toLaw ∧ ∀ t : ℝ, 0 < t → Nonempty (PadicJointMean μ u v t)

lemma PadicSampleLogBounded.const (c : ℝ) :
    PadicSampleLogBounded (fun _ : PadicSample u v t => c) :=
  (ProductFormula.PadicLogBounded.const c).comp _

lemma PadicSampleLogBounded.bdd {f : PadicSample u v t → ℝ} (c : ℝ) (h : ∀ s, |f s| ≤ c) :
    PadicSampleLogBounded f :=
  (PadicSampleLogBounded.const c).mono_abs h

namespace PadicJointMean

variable {μ : ProductFormula.Law p} (ℬ : PadicJointMean μ u v t)

@[simp] lemma const (c : ℝ) : ℬ.paid (fun _ => c) = c :=
  (ℬ.project (fun _ => c)).trans (μ.paid_const c)

lemma mono {f g} (hf : PadicSampleLogBounded f) (hg : PadicSampleLogBounded g) (h : ∀ s, f s ≤ g s) :
    ℬ.paid f ≤ ℬ.paid g := by
  rw [← sub_nonneg, ← mean_sub]
  exact ℬ.nonneg (hg.sub hf) (fun s => sub_nonneg.mpr (h s))

include ℬ

lemma nonempty : Nonempty (PadicSample u v t) := by
  by_contra! he
  have e : (fun _ : PadicSample u v t => (1:ℝ)) = (fun _ => 0) := Subsingleton.elim ..
  exact one_ne_zero ((ℬ.const 1).symm.trans ((congrArg ℬ.paid e).trans (ℬ.const 0)))

lemma tpos : 0 < t := ℬ.nonempty.some.P.tpos

end PadicJointMean

namespace PadicSample

variable (s : PadicSample u v t)

lemma π_apply (x : ℂ) : s.π x = u.ι (s.σ x) := rfl
lemma norm_π (x : ℂ) : ν (s.π x) = ‖s.σ x‖ := u.norm _

lemma conjugated_ne {x : X → ℂ} (hx : x ≠ 0) : s.π ∘ x ≠ 0 :=
  fun h => hx (funext fun i => s.π.injective ((congrFun h i).trans (map_zero s.π).symm))

variable [Finite X] [Nonempty X]

lemma upper (L : Layout Plane X) (x : X → ℂ) :
    s.P.log L (s.π ∘ x) ≤ ice v L x + t * (ProductFormula.padicPlace s.σ).lmax x := by
  let := Fintype.ofFinite X
  by_cases hx : x = 0
  · simp [hx, show s.π ∘ 0 = (0 : X → ℂ) from funext fun _ => map_zero _,
      NonarchimedeanPrice.log, s.P.zero, ice, v.zero]
  have hp := zero_lt_one.trans_le (v.one_le L hx)
  have hx' := s.conjugated_ne hx
  have he := vectorSupNorm_pos hx'
  rw [u.lmax_eq, ice, ← Real.log_rpow he, ← Real.log_mul hp.ne' (Real.rpow_pos_of_pos he _).ne']
  exact Real.log_le_log (s.P.pos L hx') (s.friendly.upper L (by simp))

lemma lower (L : Layout Plane X) (x : X → ℂ) :
    t * (ProductFormula.padicPlace s.σ).lmax x ≤ s.P.log L (s.π ∘ x) := by
  let := Fintype.ofFinite X
  by_cases hx : x = 0
  · simp [hx, show s.π ∘ 0 = (0 : X → ℂ) from funext fun _ => map_zero _,
      NonarchimedeanPrice.log, s.P.zero]
  have he := vectorSupNorm_pos (s.conjugated_ne hx)
  rw [u.lmax_eq, ← Real.log_rpow he]
  exact Real.log_le_log (Real.rpow_pos_of_pos he _) (s.P.eu_le L _)

end PadicSample

lemma PadicSampleLogBounded.price [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ) :
    PadicSampleLogBounded (fun s : PadicSample u v t => s.P.log L (s.π ∘ x)) :=
  ((LogBoundedOn.lmax x).const_mul t).sandwich
    ((PadicSampleLogBounded.const (ice v L x)).add ((LogBoundedOn.lmax x).const_mul t))
    (fun s => s.lower L x) (fun s => s.upper L x)

end PadicSchanuel.PlaceComparison
end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

/-- Both thermal bridges within reach (after adjusting any split law). -/
def GlobalCouplingExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ (_ : HasFullValueGroup) (u : LocalPriceExtension p) (v : Profile),
    v.Tight ∧ Score.Conic v ∧ ProductFormula.Adjustable (HasLocalCouplings u v)

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
