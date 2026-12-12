module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Move

/-!
# Joint means on embeddings and prices

The mean is invariant under translation of the tensor sites. Its marginal on embeddings is the
archimedean part of the product-formula mean. A lower bound involving a norm term at the finite
places holds for every tensor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open Tensor Tensor.Flat ThermalPrice

namespace Place

variable {X : Type*} (w : Place)

/-- Log max-norm at a place, with default zero. -/
def lmax (x : X → ℂ) : ℝ :=
  Real.log (⨆ i, w.abv (x i))

@[simp] lemma lmax_zero [Nonempty X] : w.lmax (0 : X → ℂ) = 0 := by simp [lmax]

variable [Finite X]

lemma le_exp_lmax (x : X → ℂ) (i : X) : w.abv (x i) ≤ Real.exp (w.lmax x) :=
  (le_ciSup (f := fun i => w.abv (x i)) (Set.finite_range _).bddAbove i).trans
    (Real.le_exp_log _)

lemma lmax_le {x : X → ℂ} (hx : x ≠ 0) {r : ℝ} (hr : ∀ i, w.abv (x i) ≤ Real.exp r) :
    w.lmax x ≤ r := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  let : Nonempty X := ⟨i⟩
  refine (Real.log_le_iff_le_exp ?_).mpr (ciSup_le hr)
  exact (w.abv.pos hi).trans_le
    (le_ciSup (f := fun i => w.abv (x i)) (Set.finite_range _).bddAbove i)

end Place

lemma LogBoundedOn.lmax {ι X : Type*} {π : ι → Place} [Finite X] [Nonempty X] (x : X → ℂ) :
    LogBoundedOn π (fun i => (π i).lmax x) := by
  let := Fintype.ofFinite X
  refine (sum Finset.univ fun j _ => (log (π := π) (x j)).abs).mono_abs fun i => ?_
  obtain ⟨j, e⟩ := exists_eq_ciSup_of_finite (f := fun j => (π i).abv (x j))
  rw [Place.lmax, ← e]
  exact Finset.single_le_sum (f := fun j => |(π i).log (x j)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

@[ext] structure Sample (v : Profile) (t : ℝ) where
  σ : Arch
  P : Thermal t
  friendly : ProfileBound P v σ ⊤

variable {v : Profile} {t : ℝ}

instance [Small.{0} (Thermal t)] : Small.{0} (Sample v t) :=
  small_of_injective (f := fun s => (s.σ, s.P))
    (fun _ _ h => Sample.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

abbrev SampleLogBounded : (Sample v t → ℝ) → Prop :=
  LogBoundedOn (fun s => .arch s.σ)

lemma SampleLogBounded.const (c : ℝ) : SampleLogBounded (v := v) (t := t) (fun _ => c) :=
  (ArchLogBounded.const c).comp _

lemma SampleLogBounded.bdd {f : Sample v t → ℝ} (c : ℝ) (h : ∀ s, |f s| ≤ c) :
    SampleLogBounded f :=
  (SampleLogBounded.const c).mono_abs h

structure JointMean (μ : Law) (v : Profile) (t : ℝ) where
  arch : (Sample v t → ℝ) →ₗ[ℝ] ℝ
  nonneg : ∀ {f}, SampleLogBounded f → (∀ s, 0 ≤ f s) → 0 ≤ arch f
  project (f : Arch → ℝ) : arch (fun s => f s.σ) = μ.arch f
  bridge {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X} {r : ℝ}
    (h : Move t L L' r) (x : X → ℂ) (hx : x ≠ 0) :
    2 * ice v L' x - ice v L x + r ≤
      arch (fun s => s.P.log L (s.σ ∘ x)) + t * μ.fin (fun w => (Place.fin w).lmax x)
  slide : Plane → Sample v t → Sample v t
  slide_σ (z : Plane) (s : Sample v t) : (slide z s).σ = s.σ
  slide_ρ (z : Plane) (s : Sample v t) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → ℂ) :
    (slide z s).P.ρ L x = s.P.ρ (L.map (z + ·)) x
  stationary (z : Plane) {f} (hf : SampleLogBounded f) :
    arch (fun s => f (slide z s)) = arch f

namespace JointMean

variable {μ : Law} (ℬ : JointMean μ v t)

attribute [simp] slide_σ

@[simp] lemma const (c : ℝ) : ℬ.arch (fun _ => c) = c :=
  (ℬ.project (fun _ => c)).trans (μ.arch_const c)

lemma mono {f g} (hf : SampleLogBounded f) (hg : SampleLogBounded g) (h : ∀ s, f s ≤ g s) :
    ℬ.arch f ≤ ℬ.arch g := by
  rw [← sub_nonneg, ← mean_sub]
  exact ℬ.nonneg (hg.sub hf) (fun s => sub_nonneg.mpr (h s))

lemma light_slide (z : Plane) {f} (hf : SampleLogBounded f) :
    SampleLogBounded (fun s => f (ℬ.slide z s)) := by
  simpa only [slide_σ] using hf.comp (ℬ.slide z)

include ℬ

lemma nonempty : Nonempty (Sample v t) := by
  by_contra! he
  have e : (fun _ : Sample v t => (1:ℝ)) = (fun _ => 0) := Subsingleton.elim ..
  exact one_ne_zero ((ℬ.const 1).symm.trans ((congrArg ℬ.arch e).trans (ℬ.const 0)))

lemma tpos : 0 < t := ℬ.nonempty.some.P.tpos

end JointMean

def Source (v : Profile) (μ : Law) : Prop := ∀ t : ℝ, 0 < t → Nonempty (JointMean μ v t)

end OAI.NumberTheory.Transcendence.Schanuel.Places
