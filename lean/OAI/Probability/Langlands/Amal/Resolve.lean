module

public import OAI.Probability.Langlands.Amal.Stock
public import OAI.Probability.Langlands.Amal.Rain
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Marginals after collapse
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Filter MeasureTheory
open scoped Topology

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
local notation "K" => Cube S A

namespace Stock
variable {W : World A} (s : Stock Λ W)

@[instance_reducible] def shower (σ : Spectrum s.paper) (c : Compression Λ ℕ A) :
    Shower Λ A :=
  ⟨s.paper,σ,s.paper_eq.symm ▸ iid_dispersal s.iid,c⟩

end Stock

namespace Spectrum

omit [TensorMeasured A] in
private theorem conclude {raw : K} (σ : Spectrum raw) (z : K) (h : ∀ᵐ y ∂σ.μ, y = z)
    {κ : Type} (e : κ ↪ ℕ) {E} {p} (hp : Probe E p) :
    Tendsto (fun i => obs (p i) (project e raw)) late
      (𝓝 (E.indicator (fun _ => (1:ℝ)) (project e z))) := by
  have hl := σ.capture (hp.lift e)
  rw [← integral_indicator_one (hp.lift e).measurable, integral_congr_ae (g := fun _ =>
    E.indicator (fun _ => (1:ℝ)) (project e z)) ?_] at hl
  · simpa [obs_project] using hl
  · filter_upwards [h] with y hy
    classical
    simp [hy,Set.indicator]

theorem identify {raw : K} (σ : Spectrum raw) (z : K) (h : ∀ᵐ y ∂σ.μ, y = z)
    {κ : Type} (e : κ ↪ ℕ) (z' : Cube (Slots Λ κ) A)
    (c : Compression Λ κ A)
    (ht : ∀ {E} {p}, Probe E p →
      Tendsto (fun i => obs (p i) (project e raw)) late (𝓝 (E.indicator (fun _ => (1:ℝ)) z'))) :
    project e z = z' := by
  refine cube_ext (fun t => ?_)
  have hi (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) : u ≤ obs t (project e z) ↔ u ≤ obs t z' := by
    obtain ⟨p,hp⟩ := c.threshold t hu hu'
    have he := tendsto_nhds_unique (σ.conclude z h e hp) (ht hp)
    by_cases u ≤ obs t (project e z) <;> by_cases u ≤ obs t z' <;>
      simp [Set.indicator, *] at he ⊢
  apply le_antisymm
  · by_contra! hl
    exact hl.not_ge ((hi _ ((obs_nonneg _ _).trans_lt hl) (obs_le_one _ _)).mp le_rfl)
  · by_contra! hl
    exact hl.not_ge ((hi _ ((obs_nonneg _ _).trans_lt hl) (obs_le_one _ _)).mpr le_rfl)

theorem symmetric {raw : K} (σ : Spectrum raw) (z : K) (h : ∀ᵐ y ∂σ.μ, y = z)
    (hr : Dispersal raw) (c : Compression Λ ℕ A) (e : ℕ ↪ ℕ) : project e z = z := by
  apply σ.identify z h e z c
  intro E p hp
  have refl (y : K) : project (.refl ℕ) y = y := by
    refine cube_ext (fun t => ?_)
    rw [obs_project, Test.push,
      show (color (.refl ℕ) : S →* S) = .id _ from MonoidHom.ext Slots.color_refl,push_id]
  rw [hr.symmetry]
  simpa only [refl] using σ.conclude z h (.refl ℕ) hp

end Spectrum

namespace Stock

variable {W : World A} (s : Stock Λ W)

private def pick (n : ℕ) : Unit ↪ ℕ := ⟨fun _ => n,fun _ _ _ => rfl⟩

private theorem picked (n) :
    project (pick n) s.paper = (s.pin.pull (Slots.project ())).law W := by
  have e : (color (pick n) : Slots Λ Unit →* S) = (single n).comp (Slots.project ()) := by
    ext x : 1
    rw [MonoidHom.comp_apply]
    exact (eq_color (pick n) (fun | () => row_single_eq ..)
      (fun _ hi => row_single_ne (fun he => hi ⟨(),he.symm⟩) _)).symm
  refine cube_ext (fun t => ?_)
  rw [obs_project,s.rk_paper, (s.pin.pull _).obs_law W s.pin_mass,Test.f_push,e,
    ← push_push,s.rk_single,Env.rk_push]

/-- Single deterministic clean law preserving every one-color observation. -/
structure Resolution where
  V : World A
  pure : Env S V.B
  clean : pure.Clean V
  symmetric (e : ℕ ↪ ℕ) {X Y : A} (f : Arr S X Y) :
    pure.rk V (push (color e) f) = pure.rk V f
  margin (n) {X Y : A} (f : Arr Rtr X Y) :
    pure.rk V (push (single n) f) = s.pin.rk W f

theorem resolve [AllLengths A] (σ : Spectrum s.paper)
    (c : Compression Λ ℕ A) (c' : Compression Λ Unit A)
    (r : (s.shower σ c).Rigid) :
    ∃ l : Resolution s, ∀ᵐ y ∂σ.μ, y = l.pure.law l.V := by
  obtain ⟨z,h⟩ : ∃ z, ∀ᵐ y ∂σ.μ, y = z := r.collapse
  obtain ⟨_,m,rfl⟩ := (σ.full.and h).exists
  obtain ⟨V,T,cT,rfl⟩ := σ.clean _ m

  refine ⟨⟨V,T,cT,?_,?_⟩,h⟩
  · intro e X Y f
    have he := σ.symmetric _ h (s.shower σ c).disp c e
    rw [law_project] at he
    rw [Env.rk_push,rk_eq_of_law he rfl]
  · intro n X Y f
    have he : project (pick n) (T.law V) = (s.pin.pull (Slots.project ())).law W := by
      apply σ.identify _ h _ _ c'
      intro E p hp
      rw [s.picked]
      exact hp.clean_capture ⟨_,_,s.split.clean s.pin_mass,rfl⟩
    rw [law_project] at he
    have hf := rk_eq_of_law he (cT.norm.trans s.pin_mass.symm) (push (single ()) f)
    simpa only [← Env.rk_push,push_push,
      show (color (pick n)).comp (single ()) = (single n : Rtr →* S) from
        MonoidHom.ext fun x => color_single _ () x,
      show (Slots.project ()).comp (single ()) = MonoidHom.id Rtr from
        MonoidHom.ext fun x => row_single_eq _ x,
      push_id] using hf

end Stock

end OAI.Probability.Langlands.Amal
