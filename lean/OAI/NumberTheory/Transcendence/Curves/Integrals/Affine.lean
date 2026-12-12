module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Traverse

/-!
# Affine covariance

Apply `z ↦ c z + d` in tandem with forgetting some punctures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Tangent Analytic Series

def poleAffine {k : Type*} [Field k] (c : kˣ) (d : k) (x : Endpoint k) : Endpoint k :=
  (c * x.1 + d, c * x.2)

namespace Tangent

variable {α β : Type} {p : α ↪ ℂ} {q : β ↪ ℂ} {j : β → α} {c : ℂˣ} {d : ℂ}
  (h : ∀ i, q i = c * p (j i) + d)

include h

theorem affine_mem {z} (hz : z ∈ poleDomain p) :
    (c : ℂ) * z + d ∈ poleDomain q := by
  rw [mem_poleDomain] at hz ⊢
  intro i
  rw [h]
  exact fun he => hz _ (mul_left_cancel₀ c.ne_zero (add_right_cancel he))

def affineMap (h : ∀ i, q i = c * p (j i) + d) :
    C(poleDomain p, poleDomain q) where
  toFun z := ⟨c * (z:ℂ) + d, affine_mem h z.prop⟩
  continuous_toFun := by fun_prop

theorem hol_affineMap (z) : HolAt (affineMap h) z :=
  regAt_subtype.mpr ((regAt_const.mul regAt_subtype_val).add regAt_const)

theorem poleForm_affine (i) :
    OneForm.pull _ (hol_affineMap h) (poleForm q i) = poleForm p (j i) := by
  ext f z hf
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ hf,
    poleForm_eval _ _ ((hol_affineMap h _).comp hf)]
  let g (z) := (f z : ℂ)
  change deriv (fun z => c * g z + d) z / (c * g z + d - q i) = _
  have dg : DifferentiableAt ℂ g z :=
    (regAt_subtype_val.comp hf).analyticAt.differentiableAt
  rw [h, add_sub_add_right_eq_sub, ← mul_sub, deriv_add_const, deriv_const_mul _ dg,
    mul_div_mul_left _ _ c.ne_zero]

theorem affine_slit {x z} (hz : z ∈ slit p x) :
    (c : ℂ) * z + d ∈ slit q (c * x + d) := by
  intro i hi
  have hi' : x ≠ p (j i) := fun he => hi (by rw [he, h])
  rw [h, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ c.ne_zero]
  exact hz _ hi'

theorem affine_scaled (x z) :
    scaled q (c * x + d) (c * z + d) = relabel j (scaled p x z) := by
  rw [scaled, scaled, relabel_letters]
  congr 1
  funext i
  simp [h, c.ne_zero, ← mul_sub, mul_div_mul_left _ _ c.ne_zero]

theorem affine_residue (x) :
    residue q (c * x + d) = relabel j (residue p x) := affine_scaled h x x

variable [Finite α] [Finite β]

theorem affine_poleHolonomy {x y : poleDomain p} (γ : πpath x y) (b : Bound) :
    poleHolonomy q b (γ.map (affineMap h)) = relabel j (poleHolonomy p b γ) := by
  unfold poleHolonomy
  rw [holonomy_map _ _ _ _ (hol_affineMap h)]
  simp_rw [poleForm_affine h]
  refine Series.ext fun l hl => ?_
  rw [holonomy_apply _ _ hl, relabel_apply, holonomy_apply _ _ (by simpa),
    List.map_map]
  rfl

theorem affine_gauge {x z} (hz : z ∈ slit p x) :
    gauge q (c * x + d) (c * z + d) = relabel j (gauge p x z) := by
  let A z := relabel j (scaled p x z)
  have h₁ : IsLogGauge (slit p x) x A (fun z => relabel j (gauge p x z)) :=
    { analytic l := by simp_rw [relabel_apply]; exact analytic_gauge p x _
      center := by simp
      eqn z hz hn := by
        simpa [A] using ((gauge_spec p x).eqn z hz hn).relabel j }
  have h₂ : IsLogGauge (slit p x) x A
      (fun z => gauge q (c * x + d) (c * z + d)) := by
    constructor
    · exact fun l z hz =>
        (analytic_gauge q _ l _ (affine_slit h hz)).comp
          (f := fun z => c * z + d)
          ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
    · simp
    · intro z hz hn
      have he : (c : ℂ) * z + d ≠ c * x + d := by simp [c.ne_zero, hn]
      have ds : HasDerivAt (fun z => c * z + d) (c : ℂ) z := by
        simpa using ((hasDerivAt_id' z).const_mul (c:ℂ)).add_const d
      have g := ((gauge_spec q _).eqn _ (affine_slit h hz) he).comp
        (a := fun z => c * z + d) ds
      rw [add_sub_add_right_eq_sub, ← mul_sub, mul_inv, smul_smul, mul_inv_cancel_left₀ c.ne_zero,
        affine_scaled h, affine_scaled h] at g
      exact g
  exact h₂.unique (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => by simp [A]) h₁ hz

theorem affine_frame {x z} (hz : z ∈ slit p x) (w) :
    frame q (c * x + d) (c * z + d) w = relabel j (frame p x z w) := by
  simp [frame, affine_gauge h hz, affine_residue h]

end Tangent

section
variable {α β : Type} [Finite α] [Finite β] {p : α ↪ ℂ} {q : β ↪ ℂ}
  {x y : Endpoint ℂ}

theorem IsTraverse.affine {V} (hv : IsTraverse p x y V)
    (j : β → α) (c : ℂˣ) (d : ℂ) (h : ∀ i, q i = c * p (j i) + d) :
    IsTraverse q (poleAffine c d x) (poleAffine c d y) (relabel j V) := by
  let f {x} (a : Anchor p x) : Anchor q (poleAffine c d x) :=
    ⟨affineMap h a.z, a.w, affine_slit h a.slit_mem, by
      rcases a.log_eq with hx|he
      · left; exact affine_mem h hx
      · right
        change c * (a.z:ℂ) + d - (c * x.1 + d) = Complex.exp a.w * ((c:ℂ) * x.2)
        rw [add_sub_add_right_eq_sub, ← mul_sub, he]
        ring⟩
  have hf {x} (a : Anchor p x) : (f a).hol = relabel j a.hol :=
    affine_frame h a.slit_mem _
  obtain ⟨a, b, γ, e⟩ := hv
  refine ⟨f a, f b, γ.map (affineMap h), ?_⟩
  rw [hf, hf, affine_poleHolonomy, ← map_mul, ← map_mul, e]

theorem PathRat.affine_mem {n v} (hv : v ∈ PathRat p x y n)
    (j : β → α) (c : ℂˣ) (d : ℂ) (h : ∀ i, q i = c * p (j i) + d) :
    relabel j v ∈ PathRat q (poleAffine c d x) (poleAffine c d y) n := by
  refine PathRat.induction ?_ ?_ ?_ ?_ hv
  · intro V hV
    rw [← trunc_relabel]
    exact (hV.affine j c d h).mem _
  · simp
  · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro r _ ha; rw [map_rat_smul]; exact Submodule.smul_mem _ _ ha

theorem PathRat.relabel_mem {n v} (hv : v ∈ PathRat p x y n)
    (j : β → α) (h : ∀ i, q i = p (j i)) :
    relabel j v ∈ PathRat q x y n := by
  simpa [poleAffine] using PathRat.affine_mem (q := q) hv j 1 0 (by simp [h])

end

end OAI.NumberTheory.Transcendence.Curves
