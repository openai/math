module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.DensityPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Balance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDepthIntegrability

/-!
# Prices in a real frame
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

open Expo Heat

namespace StateSpace.DensityPrimitive

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}

section

variable [A.Spry] {ι : Type} [Finite ι]
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} {Ω : Expo p}
variable {ρ : deck p → Matrix ι ι ℤ}
variable {B : Form (StateSpace A t ι)}

/-- All choices agree on total costs on fields with integral monodromy.
Same observation as `Adapters`, now local to a single surface. -/
lemma mono [StateCosts] (h : DensityPrimitive Ω B)
    {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) :
    Ω.J B f = total Ω f :=
  tendsto_nhds_unique (h.tendsto hf) (isTariff_tariff.tendsto _ hf)

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] [StateLaws]

section
variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} {Ω : Expo p}
variable {ρ : deck p → Matrix ι ι ℤ}

variable {B : Form (StateSpace A t ι)} {r : deck p →* (StateSpace A t ι ≃ᵢ StateSpace A t ι)}
  (h : DensityPrimitive Ω B) (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) (hρ : IsIntegralRep ρ)
  (hr : ∀ γ x, (r γ x).act M = (x.act M).act ((ρ γ).map Int.cast))

include h hM hρ hr

lemma frame_maps (γ : deck p) : WMap (r γ) ∧ B.MapsTo B (r γ) := by
  let m := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM
  let g := hρ.realHom γ
  let a := realAction A t ι
  have eq : a m * r γ = a g * a m := IsometryEquiv.ext (hr γ)
  let c := m⁻¹ * (g * m)
  have : r γ = a c := by dsimp only [c]; rw [map_mul,map_inv,map_mul,← eq,inv_mul_cancel_left]
  rw [this]
  exact ⟨wMap_act c.det_ne_zero,h.symmetry _ c.det_ne_zero⟩

lemma frame [StateCosts] [A.Spry] [MeshCosts.Scale.{1,1}]
    {f : T → StateSpace A t ι} (hf : Equivariant r f) (hs : Ω.Regular f) :
    Ω.J B f = total Ω f ∧
      Ω.J B f = total Ω (fun x => (f x).act M) ∧ Hosts Ω ρ (fun x => (f x).act M) := by
  have hm : Hosts Ω ρ (fun x => (f x).act M) :=
    ⟨hρ, fun γ x => by rw [hf γ x, hr], hs.post (isometry_act hM).lipschitzWith⟩
  rw [← hs.same (isometry_act hM) (h.symmetry M hM), h.mono hm]
  exact ⟨(StateCosts.counter ..).frame hs M hM,rfl,hm⟩
end

variable [StateCosts] [A.Spry] [MeshCosts.Scale.{1,1}] [Harbor]
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [MeasurableSpace S] [BorelSpace S]
  {g : ConformalMetric S} {k : Kind} {p : k.Plane → S}
variable {B : Form (StateSpace A t ι)}

lemma ready_frame (hp : Fleet k p) (hg : Fits k p g)
    (w : ∀ hc : Coast g p, DensityPrimitive (.shore g hc) B)
    (M : Matrix ι ι ℝ) (hM : M.det ≠ 0)
    {ρ : deck p → Matrix ι ι ℤ} (hρ : IsIntegralRep ρ)
    {r : deck p →* (StateSpace A t ι ≃ᵢ StateSpace A t ι)}
    (hr : ∀ γ x, (r γ x).act M = (x.act M).act ((ρ γ).map Int.cast)) :
    Ready g B r := by
  have c := Harbor.coast hp hg
  let Ω := Expo.shore g c
  have h : DensityPrimitive Ω B := w _
  have maps := h.frame_maps M hM hρ hr
  refine ⟨hp,hg,h.valid,fun γ => (maps γ).1,fun γ => (maps γ).2,?_⟩
  intro f j hf hj s
  change Ω.J B _ ≤ (1 - (s : ℝ)) * Ω.J B f + _ * Ω.J B j
  have cf := h.frame M hM hρ hr hf.eqv hf.span
  have cj := h.frame M hM hρ hr hj.eqv hj.span
  have conv := (StateCosts.counter ..).convex cf.2.2 cj.2.2 s
  simp_rw [← (isometry_act hM).map_chord] at conv
  have rg : Ω.Regular (fun x => chord (f x) (j x) s) := Regular.chord hf.span hj.span s
  rw [cf.2.1, cj.2.1, ← rg.same (isometry_act hM) (h.symmetry M hM), h.mono conv.1]
  exact conv.2
end StateSpace.DensityPrimitive

theorem PrimitiveCosts.of_prerequisites [StateLaws] [StateCosts] [MeshCosts.Scale.{1,1}] [Harbor] :
    PrimitiveCosts where
  palm Ω h := ⟨h.valid,h.symmetry,h.tendsto Ω⟩
  house_iff := StateSpace.house_iff
  mono h := h.mono
  frame_maps h M hM _ hρ _ hr := h.frame_maps M hM hρ hr
  frame h M hM _ hρ _ hr := fun hf => h.frame M hM hρ hr hf
  ready_frame := StateSpace.DensityPrimitive.ready_frame
  ready := by
    intro _ A _ _ _ _ ι _ _ _ _ _ _ _ _ _ _ _ hp hg h _ hρ
    classical
    cases nonempty_fintype ι
    refine StateSpace.DensityPrimitive.ready_frame hp hg h 1 (by simp) hρ (fun γ x => ?_)
    rw [StateSpace.act_one,StateSpace.act_one,StateSpace.monodromy_apply hρ]
end OAI.NumberTheory.Transcendence.PeriodBounds
