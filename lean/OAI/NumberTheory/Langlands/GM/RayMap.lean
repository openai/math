module

public import OAI.NumberTheory.Langlands.GM.Shape.WordMap
public import OAI.NumberTheory.Langlands.GM.Flame
public import OAI.NumberTheory.Langlands.GM.Forms
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Galois stability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


variable {s : Shape ι J} {v : J → ℂ} {D : Subfield ℂ} {σ : ℂ ≃+* ℂ}

omit [DecidableEq J] in
private lemma move_vec (σ : ℂ ≃+* ℂ) (M : Matrix J J ℂ) (v : J → ℂ) :
    M.map σ *ᵥ (σ ∘ v) = σ ∘ (M *ᵥ v) :=
  funext fun i => (RingHom.map_mulVec (σ : ℂ →+* ℂ) M v i).symm

lemma Shape.Fixed.sigma (hg : GM.Stable D G) (hσ : Fixes D σ)
    (hv : s.Fixed G v) : s.Fixed G (σ ∘ v) := by
  intro h hh
  obtain ⟨h,rfl⟩ := (glCongr σ).surjective h
  rw [act_map, move_vec, hv h ((hg.mem_iff hσ).mp hh)]

lemma Tangent.sigma (hc : HasCut G) (hg : Stable D G) (hσ : Fixes D σ)
    (hx : Tangent G X) : Tangent G (X.map σ) := by
  obtain ⟨I,if',id',s,h⟩ := hc
  apply h.tangent
  intro v hv
  have hz := (hv.sigma hg hσ.symm).infinitesimal hx
  rw [Shape.da_map, show v = σ ∘ (σ.symm ∘ v) by ext; simp, move_vec, hz]
  ext; simp

lemma Ray.sigma (hc : HasCut G) (hg : Stable D G) (hσ : Fixes D σ)
    (hx : Ray α X) : Ray α (X.map σ) :=
  ⟨hx.tan.sigma hc hg hσ, fun i j h => hx.shift i j (by simpa using h)⟩

lemma sigma_aisle (hc : HasCut G) (hg : Stable D G) (hσ : Fixes D σ)
    {r : Weight G → Prop} (hx : X ∈ aisle r) : X.map σ ∈ aisle r := by
  induction hx using Submodule.span_induction with
  | mem X h =>
    obtain ⟨α,hα,hx⟩ := h
    exact (hx.sigma hc hg hσ).aisle_mem hα
  | zero =>
    change σ.mapMatrix 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  | add X Y _ _ h k =>
    change σ.mapMatrix (X+Y) ∈ _
    rw [map_add]
    exact Submodule.add_mem _ h k
  | smul c X _ h =>
    rw [show (c • X).map σ = σ c • X.map σ by ext; simp]
    exact Submodule.smul_mem _ _ h

lemma stable_embers (hc : HasCut G) (hg : Stable D G) (s : Shape ι J) (w : Weight G) :
    StableSpace D (s.embers w) := by
  intro σ hσ v hv
  change s.Flame w v at hv
  refine ⟨fun i h => hv.node i (by simpa using h), wing_induct _ ?_ ?_⟩
  · intro X hx
    have hy := sigma_aisle hc hg hσ.symm hx
    have hz : s.da (X.map σ.symm) *ᵥ v = 0 :=
      Shape.Fixed.infinitesimal (G := UpWing G) (s := s) hv.up
        (fun z => uexp_wing ((aisle _).smul_mem _ hy))
    change s.act _ *ᵥ _ = _
    rw [Shape.act_uexp]
    apply exp_fixed
    rw [show X = (X.map σ.symm).map σ by ext; simp, Shape.da_map, move_vec, hz]
    ext; simp
  · intro a b ha hb
    rw [s.play_mul, hb, ha]

lemma ray_rational_test (hc : HasCut G) (hg : Stable D G) (α : Weight G)
    (V : Submodule ℂ A)
    (h : ∀ X, Ray α X → (∀ i j, X i j ∈ D) → X ∈ V) {X} (hx : Ray α X) : X ∈ V := by
  let L : (ι × ι → ℂ) →ₗ[ℂ] A := {
    toFun := fun x => Matrix.of (fun i j => x (i,j))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let U : Submodule ℂ (ι × ι → ℂ) := {
    carrier := {x | Ray α (L x)}
    add_mem' := fun hx hy =>
      ⟨hc.add hx.tan hy.tan, Pattern.add hx.shift hy.shift⟩
    zero_mem' := ⟨tangent_zero _, fun _ _ h => (h rfl).elim⟩
    smul_mem' := fun _ _ hx => Ray.smul hx _ }
  have stable : StableSpace D U := fun _ hσ _ hx => Ray.sigma hc hg hσ hx
  have le := stable.le_of_rational (V.comap L) (fun x hx hr =>
    h (L x) hx (fun i j => hr (i,j)))
  exact le (show (fun p => X p.1 p.2) ∈ U from hx)
