module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Monopole.PrescriptionPullbackDef
public import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# Prescriptions

Naturality under rotation, smoothness after combining, pullback, and operations.
The results here don't require validity of any of the bundles.
-/

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole.Prescription
open Manifolds Filter Topology Set

variable {X Y V W : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (ρ : SpinGaugeGroup →G (V ≃L[ℝ] V)) (σ : SpinGaugeGroup →G (W ≃L[ℝ] W))
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {τ : SpinGaugeGroup →G (U ≃L[ℝ] U)}

section Point

@[simp] theorem rotate_one (f : V → W) : rotate ρ σ 1 f = f := by
  funext v; rw [rotate, map_one, map_one, map_one]; rfl

theorem rotate_mul (a b : SO4) (f : V → W) :
    rotate ρ σ (a*b) f = rotate ρ σ a (rotate ρ σ b f) := by
  funext v; rw [rotate, map_mul, map_mul, map_mul]; rfl

@[simp] theorem rotate_zero (a : SO4) : rotate ρ σ a 0 = 0 := by
  funext v; exact map_zero _

theorem pull_one (φ : X → Y) (f : Y → V → W) : pull ρ σ φ 1 f = f ∘ φ := by
  funext x; exact rotate_one _ _ _

variable {ρ σ} {f g : V → W}

theorem GaugeEquivariant.comb (hf : GaugeEquivariant ρ σ f) (k : SpinGaugeGroup)
    (hk : SpinGaugeGroup.rot k = 1) (v : V) :
    f (ρ k v) = σ k (f v) := by
  simpa [SpinGaugeGroup.gauge_vert, hk] using hf (SpinGaugeGroup.vert k) v

/-- Rotating a gauge-equivariant map: the formula works with *any* lift to the
combined group, so the chosen splitting is immaterial. -/
theorem GaugeEquivariant.rotate_apply (hf : GaugeEquivariant ρ σ f) (k : SpinGaugeGroup) (v : V) :
    rotate ρ σ (SpinGaugeGroup.rot k) f (ρ k v) = σ k (f v) := by
  let a := SpinGaugeGroup.split (SpinGaugeGroup.rot k)
  apply (σ a).symm.injective
  change (σ a).symm (σ a _) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have h := hf.comb (a⁻¹ * k) (by simp [a]) v
  rw [map_mul, map_mul, map_inv, map_inv] at h
  exact h

theorem GaugeEquivariant.rotate_eq (hf : GaugeEquivariant ρ σ f) (k : SpinGaugeGroup) :
    rotate ρ σ (SpinGaugeGroup.rot k) f = fun v => σ k (f ((ρ k).symm v)) := by
  funext v
  rw [← hf.rotate_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem GaugeEquivariant.rotate (hf : GaugeEquivariant ρ σ f) (a : SO4) : GaugeEquivariant ρ σ
    (rotate ρ σ a f) := by
  intro g v
  obtain ⟨w,rfl⟩ := (ρ (SpinGaugeGroup.split a)).surjective v
  have h := hf.rotate_apply (SpinGaugeGroup.gauge g * SpinGaugeGroup.split a) w
  rw [map_mul, SpinGaugeGroup.rot_gauge, SpinGaugeGroup.rot_split, one_mul, map_mul, map_mul] at h
  have h0 := hf.rotate_apply (SpinGaugeGroup.split a) w
  rw [SpinGaugeGroup.rot_split] at h0
  rw [h0]
  exact h

theorem rotate_eq_self (hf : ∀ (k : SpinGaugeGroup) (v : V), f (ρ k v) = σ k (f v)) (a : SO4) :
    rotate ρ σ a f = f := by
  funext v; rw [rotate, ← hf, ContinuousLinearEquiv.apply_symm_apply]

theorem GaugeEquivariant.add (hf : GaugeEquivariant ρ σ f) (hg : GaugeEquivariant ρ σ g) :
    GaugeEquivariant ρ σ (f + g) := by
  intro k v; rw [Pi.add_apply, Pi.add_apply, map_add, hf, hg]

theorem GaugeEquivariant.sub (hf : GaugeEquivariant ρ σ f) (hg : GaugeEquivariant ρ σ g) :
    GaugeEquivariant ρ σ (f - g) := by
  intro k v; rw [Pi.sub_apply, Pi.sub_apply, map_sub, hf, hg]

theorem GaugeEquivariant.neg (hf : GaugeEquivariant ρ σ f) : GaugeEquivariant ρ σ (-f) := by
  intro k v; rw [Pi.neg_apply, Pi.neg_apply, map_neg, hf]

theorem GaugeEquivariant.smul (hf : GaugeEquivariant ρ σ f) (a : ℝ) : GaugeEquivariant ρ σ
    (a • f) := by
  intro k v; rw [Pi.smul_apply, Pi.smul_apply, map_smul, hf]

theorem GaugeEquivariant.comp (hf : GaugeEquivariant ρ σ f) {g : U → V}
    (hg : GaugeEquivariant τ ρ g) : GaugeEquivariant τ σ (f ∘ g) := by
  intro k v; rw [Function.comp_apply, Function.comp_apply, hg, hf]

end Point

variable {ρ σ}

/-- The map in frames is given by the rotation action. -/
theorem nf_comb (B : Bundle X SpinGaugeGroup) (x : X) (f : X → V → W) (p : X × V)
    (hf : GaugeEquivariant ρ σ (f p.1)) :
    (B.push ρ).inFrames (B.push σ) x f p =
      rotate ρ σ (SpinGaugeGroup.rot (B.frame x p.1))⁻¹ (f p.1) p.2 := by
  rw [← map_inv, hf.rotate_eq, map_inv, map_inv]
  rfl

variable [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
variable {P Q : Bundle X SO4} {s t : Set X} {f g : X → V → W}

namespace SmoothEquivariantOn

theorem mono (hf : SmoothEquivariantOn P ρ σ f s) (ht : t ⊆ s) : SmoothEquivariantOn P ρ σ f t :=
  ⟨fun x hx => hf.eqv x (ht hx), fun x hx => (hf.smooth x (ht hx)).mono ht⟩

theorem congr (hf : SmoothEquivariantOn P ρ σ f s) (hg : EqOn g f s) :
    SmoothEquivariantOn P ρ σ g s :=
  ⟨fun x hx => by rw [hg hx]; exact hf.eqv x hx,
    fun x hx => (hf.smooth x hx).congr hg (hg hx)⟩

theorem of_locally (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, SmoothEquivariantOn P ρ σ f t) :
    SmoothEquivariantOn P ρ σ f s := by
  constructor
  · intro x hx
    obtain ⟨t, ht, h⟩ := h x hx
    exact h.eqv x (mem_of_mem_nhdsWithin hx ht)
  · intro x hx
    obtain ⟨t, ht, h⟩ := h x hx
    exact (h.smooth x (mem_of_mem_nhdsWithin hx ht)).mono_of_mem_nhdsWithin ht

theorem fiber_smooth (hf : SmoothEquivariantOn P ρ σ f s) {x : X} (hx : x ∈ s) : Smooth ⊤ (f x) :=
  (hf.smooth x hx).fiber_smooth

private theorem no_congr {B C : Bundle X SpinGaugeGroup}
    (hBC : B.push SpinGaugeGroup.rot = C.push SpinGaugeGroup.rot)
    (hf : ∀ x ∈ s, GaugeEquivariant ρ σ (f x)) (h : (B.push ρ).SmoothFiberMapOn (B.push σ) ⊤ f s) :
    (C.push ρ).SmoothFiberMapOn (C.push σ) ⊤ f s := by
  intro x hx
  have hin := Set.insert_eq_of_mem hx
  unfold Bundle.SmoothFiberMapWithin
  specialize h x hx
  unfold Bundle.SmoothFiberMapWithin at h
  rw [hin] at h ⊢
  have he : EqOn ((C.push ρ).inFrames (C.push σ) x f) ((B.push ρ).inFrames (B.push σ) x f)
      (Prod.fst ⁻¹' s) := by
    intro p hp
    rw [nf_comb _ _ _ _ (hf _ hp), nf_comb _ _ _ _ (hf _ hp)]
    rw [show SpinGaugeGroup.rot (B.frame x p.1) = SpinGaugeGroup.rot (C.frame x p.1) from
      congrArg (fun P => P.frame x p.1) hBC]
  filter_upwards [h, self_mem_nhdsWithin] with y h hy v
  exact (h v).congr he (he hy)

omit [TopologicalSpace X] [Space X] in
private theorem split_push (P : Bundle X SO4) :
    (P.push SpinGaugeGroup.split).push SpinGaugeGroup.rot = P := by
  ext; simp

/-- Smoothness in *any* combined bundle lifting the rotation bundle.
This gives all the consequences of nonlinear-map smoothness
(e.g. fiberwise derivative, evaluation on sections). -/
theorem smooth_comb {B : Bundle X SpinGaugeGroup}
    (hf : SmoothEquivariantOn (B.push SpinGaugeGroup.rot) ρ σ f s) :
    (B.push ρ).SmoothFiberMapOn (B.push σ) ⊤ f s :=
  no_congr (split_push _) hf.eqv hf.smooth

theorem of_comb {B : Bundle X SpinGaugeGroup} (hf : ∀ x ∈ s, GaugeEquivariant ρ σ (f x))
    (h : (B.push ρ).SmoothFiberMapOn (B.push σ) ⊤ f s) : SmoothEquivariantOn (B.push SpinGaugeGroup.rot) ρ σ f s :=
  ⟨hf, no_congr (split_push _).symm hf h⟩

theorem comp (hf : SmoothEquivariantOn P ρ σ f s) {φ : Y → X} {u : Set Y}
    (hφ : SmoothOn ⊤ φ u) (hm : MapsTo φ u s) :
    SmoothEquivariantOn (P.pull φ) ρ σ (f ∘ φ) u :=
  ⟨fun _ hy => hf.eqv _ (hm hy),
    fun y hy => (hf.smooth _ (hm hy)).pull (hφ y hy) hm⟩

theorem rotate (hf : SmoothEquivariantOn P ρ σ f s) {a : X → SO4}
    (ha : P.SmoothBundleMapOn Q ⊤ a s) :
    SmoothEquivariantOn Q ρ σ (fun x => Prescription.rotate ρ σ (a x) (f x)) s :=
  ⟨fun x hx => (hf.eqv x hx).rotate _,
    fun x hx =>
      let k := (ha x hx).push SpinGaugeGroup.split
      (k.push σ).nl.comp ((hf.smooth x hx).comp (k.push ρ).inv.nl)⟩

theorem pull (hf : SmoothEquivariantOn P ρ σ f s) {φ : Y → X} {u : Set Y}
    {a : Y → SO4} {Q : Bundle Y SO4}
    (hφ : SmoothOn ⊤ φ u) (hm : MapsTo φ u s) (ha : (P.pull φ).SmoothBundleMapOn Q ⊤ a u) :
    SmoothEquivariantOn Q ρ σ (Prescription.pull ρ σ φ a f) u :=
  (hf.comp hφ hm).rotate ha

/-- Constant prescription from any combined-equivariant smooth function. -/
theorem const {g : V → W} (he : ∀ (k : SpinGaugeGroup) (v : V), g (ρ k v) = σ k (g v))
    (hg : Smooth ⊤ g) : SmoothEquivariantOn P ρ σ (fun _ => g) s := by
  refine ⟨fun _ _ k => he _, fun x _ => ?_⟩
  exact Bundle.smoothFiberMapWithin_const_equivariant _ _ _ hg he

theorem zero : SmoothEquivariantOn P ρ σ 0 s := const (fun _ _ => (map_zero _).symm) smooth_const

theorem add (hf : SmoothEquivariantOn P ρ σ f s) (hg : SmoothEquivariantOn P ρ σ g s) :
    SmoothEquivariantOn P ρ σ (f + g) s :=
  ⟨fun x hx => (hf.eqv x hx).add (hg.eqv x hx),
   fun x hx => (hf.smooth x hx).add (hg.smooth x hx)⟩

theorem sub (hf : SmoothEquivariantOn P ρ σ f s) (hg : SmoothEquivariantOn P ρ σ g s) :
    SmoothEquivariantOn P ρ σ (f - g) s :=
  ⟨fun x hx => (hf.eqv x hx).sub (hg.eqv x hx),
   fun x hx => (hf.smooth x hx).sub (hg.smooth x hx)⟩

theorem neg (hf : SmoothEquivariantOn P ρ σ f s) :
    SmoothEquivariantOn P ρ σ (-f) s :=
  ⟨fun x hx => (hf.eqv x hx).neg,
   fun x hx => (hf.smooth x hx).neg⟩

theorem smul (hf : SmoothEquivariantOn P ρ σ f s) {a : X → ℝ} (ha : SmoothOn ⊤ a s) :
    SmoothEquivariantOn P ρ σ (fun x => a x • f x) s :=
  ⟨fun x hx => (hf.eqv x hx).smul _,
   fun x hx => (hf.smooth x hx).smul_left (ha x hx)⟩

theorem post (hf : SmoothEquivariantOn P ρ σ f s) {g : X → U → V}
    (hg : SmoothEquivariantOn P τ ρ g s) :
    SmoothEquivariantOn P τ σ (fun x => f x ∘ g x) s :=
  ⟨fun x hx => (hf.eqv x hx).comp (hg.eqv x hx),
   fun x hx => (hf.smooth x hx).comp (hg.smooth x hx)⟩

theorem prodMk (hf : SmoothEquivariantOn P ρ σ f s) {g : X → V → U}
    (hg : SmoothEquivariantOn P ρ τ g s) :
    SmoothEquivariantOn P ρ (σ.prodGL τ) (fun x v => (f x v, g x v)) s := by
  constructor
  · intro x hx k v
    dsimp only
    rw [hf.eqv x hx, hg.eqv x hx, SmoothGroupHom.prodGL_apply_apply]
  · intro x hx
    have h := (hf.smooth x hx).prodMk (hg.smooth x hx)
    exact h

theorem changeBase (hf : SmoothEquivariantOn P ρ σ f s) (h : P.SmoothBundleMapOn Q ⊤ 1 s) :
    SmoothEquivariantOn Q ρ σ f s := by
  simpa only [Pi.one_apply, rotate_one] using hf.rotate h

theorem fst : SmoothEquivariantOn P (ρ.prodGL σ) ρ (fun _ => Prod.fst) s :=
  const (fun _ _ => rfl) smooth_fst

theorem snd : SmoothEquivariantOn P (ρ.prodGL σ) σ (fun _ => Prod.snd) s :=
  const (fun _ _ => rfl) smooth_snd

theorem id : SmoothEquivariantOn P ρ ρ (fun _ => id) s :=
  const (fun _ _ => rfl) smooth_id

end SmoothEquivariantOn
end Yamabe.Monopole.Prescription

end

end OAI
