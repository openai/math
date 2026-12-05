module

public import OAI.Yamabe.Monopole.QuaternionGroup
public import OAI.Yamabe.Monopole.QuaternionAd
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace OAI

/-!
Smoothness of maps involving unit quaternions.
-/

public section

namespace Yamabe.Monopole

open Manifolds Filter Topology
open scoped Quaternion ContDiff

variable {X : Type*} [TopologicalSpace X] [Space X]
  {n : ℕ∞} {s : Set X} {x : X}

namespace Sp1

variable {f : X → Sp1}

theorem sw_iff_coe : SmoothWithin n f s x ↔ SmoothWithin n (fun x => (f x : ℍ)) s x :=
  smoothWithin_induced_iff isometry_coe.isEmbedding.isInducing

theorem sa_iff_coe : SmoothAt n f x ↔ SmoothAt n (fun x => (f x : ℍ)) x :=
  smoothAt_induced_iff isometry_coe.isEmbedding.isInducing

theorem so_iff_coe : SmoothOn n f s ↔ SmoothOn n (fun x => (f x : ℍ)) s :=
  smoothOn_induced_iff isometry_coe.isEmbedding.isInducing

theorem smooth_iff_coe : Smooth n f ↔ Smooth n (fun x => (f x : ℍ)) :=
  smooth_induced_iff isometry_coe.isEmbedding.isInducing

@[jet] theorem sw_coe (h : SmoothWithin n f s x) : SmoothWithin n (fun x => (f x : ℍ)) s x :=
  sw_iff_coe.mp h

@[jet] theorem sw_neg (h : SmoothWithin n f s x) : SmoothWithin n (fun x => - f x) s x := by
  simpa using (smoothWithin_const (y := (-1 : Sp1))).gmul h

@[jet] theorem sw_exp {v : X → ImaginaryQuaternion} (h : SmoothWithin n v s x) :
    SmoothWithin n (fun x => Sp1.exp (v x)) s x :=
  (smooth_exp.of_le le_top).comp_smoothWithin h

end Sp1

namespace CircleLie

variable {f : X → Circle}

theorem sw_iff_coe : SmoothWithin n f s x ↔ SmoothWithin n (fun x => (f x : ℂ)) s x :=
  smoothWithin_induced_iff embed.isInducing

theorem sa_iff_coe : SmoothAt n f x ↔ SmoothAt n (fun x => (f x : ℂ)) x :=
  smoothAt_induced_iff embed.isInducing

theorem so_iff_coe : SmoothOn n f s ↔ SmoothOn n (fun x => (f x : ℂ)) s :=
  smoothOn_induced_iff embed.isInducing

theorem smooth_iff_coe : Smooth n f ↔ Smooth n (fun x => (f x : ℂ)) :=
  smooth_induced_iff embed.isInducing

@[jet] theorem sw_coe (h : SmoothWithin n f s x) : SmoothWithin n (fun x => (f x : ℂ)) s x :=
  sw_iff_coe.mp h

@[jet] theorem sw_neg (h : SmoothWithin n f s x) : SmoothWithin n (fun x => - f x) s x := by
  simpa using (smoothWithin_const (y := (-1 : Circle))).gmul h

@[jet] theorem sw_exp {v : X → ℝ} (h : SmoothWithin n v s x) :
    SmoothWithin n (fun x => Circle.exp (v x)) s x :=
  (smooth_exp.of_le le_top).comp_smoothWithin h

end CircleLie

namespace Sp1

@[jet] theorem sw_mk {q : X → ℍ} (h : SmoothWithin n q s x) (hq : ∀ y, ‖q y‖ = 1) :
    SmoothWithin n (fun y => mk (q y) (hq y)) s x := sw_iff_coe.mpr h

@[jet] theorem sw_diag {z : X → Circle} (h : SmoothWithin n z s x) :
    SmoothWithin n (fun y => diag (z y)) s x := (smooth_diag.of_le le_top).comp_smoothWithin h

variable {f : X → Sp1}

theorem smooth_a : Smooth ⊤ a := (Smooth.of_contDiff qa.contDiff).comp smooth_coe

theorem smooth_b : Smooth ⊤ b := (Smooth.of_contDiff qb.contDiff).comp smooth_coe

@[jet] theorem sw_a (h : SmoothWithin n f s x) : SmoothWithin n (fun y => (f y).a) s x :=
  (smooth_a.of_le le_top).comp_smoothWithin h

@[jet] theorem sw_b (h : SmoothWithin n f s x) : SmoothWithin n (fun y => (f y).b) s x :=
  (smooth_b.of_le le_top).comp_smoothWithin h

theorem sw_iff_ab : SmoothWithin n f s x ↔
    SmoothWithin n (fun y => (f y).a) s x ∧ SmoothWithin n (fun y => (f y).b) s x := by
  refine ⟨fun h => ⟨sw_a h, sw_b h⟩, fun h => sw_iff_coe.mpr ?_⟩
  let C := Quaternion.ofComplex.toLinearMap.toContinuousLinearMap
  have hc : Smooth n (fun p : ℂ × ℂ => C p.1 + C p.2 * (j : ℍ)) := .of_contDiff (by fun_prop)
  refine (hc.comp_smoothWithin (h.1.prodMk h.2)).congr_of_insert ?_
  exact fun y _ => (ab_eta (f y)).symm

@[jet] theorem sw_ofAB {a b : X → ℂ} (ha : SmoothWithin n a s x) (hb : SmoothWithin n b s x)
    (h : ∀ y, Complex.normSq (a y) + Complex.normSq (b y) = 1) :
    SmoothWithin n (fun y => ofAB (a y) (b y) (h y)) s x :=
  sw_iff_ab.mpr ⟨ha,hb⟩

private theorem sw_qmul {u v : X → ℍ} (hu : SmoothWithin n u s x) (hv : SmoothWithin n v s x) :
    SmoothWithin n (fun y => u y * v y) s x :=
  (Smooth.of_contDiff (contDiff_fst.mul contDiff_snd)).comp_smoothWithin (hu.prodMk hv)

@[jet] theorem sw_ad (hf : SmoothWithin n f s x) {v : X → ImaginaryQuaternion} (hv : SmoothWithin n v s x) :
    SmoothWithin n (fun y => ad (f y) (v y)) s x := by
  simp_rw [ad_apply, ← qstar_apply]
  exact (Smooth.of_contDiff ImaginaryQuaternion.im.contDiff).comp_smoothWithin
    (sw_qmul (sw_qmul (sw_coe hf) ((Smooth.of_contDiff ImaginaryQuaternion.quat.contDiff).comp_smoothWithin hv))
      ((Smooth.of_contDiff qstar.contDiff).comp_smoothWithin (sw_coe hf)))

theorem sa_normalize {q : ℍ} (h : q ≠ 0) : SmoothAt ⊤ normalize q := by
  rw [sa_iff_coe]
  have h' : SmoothAt ⊤ (fun q : ℍ => ‖q‖⁻¹ • q) q := .of_eventually_contDiffAt (by
    filter_upwards [eventually_ne_nhds h] with y hy
    exact ((contDiffAt_id.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id)
  exact h'.congr_of_eventuallyEq ((eventually_ne_nhds h).mono fun _ => coe_normalize)

@[jet] theorem sw_normalize {q : X → ℍ} (hq : SmoothWithin n q s x) (h : q x ≠ 0) :
    SmoothWithin n (fun y => normalize (q y)) s x :=
  ((sa_normalize h).of_le le_top).comp_smoothWithin hq

theorem sa_versor {v : ImaginaryQuaternion} (h : v ≠ -ImaginaryQuaternion.Z) : SmoothAt ⊤ versor v :=
  ((sa_normalize (add_Z_ne h)).comp (f := fun v => ImaginaryQuaternion.quat v + ImaginaryQuaternion.quat ImaginaryQuaternion.Z)
    (.of_contDiff (by fun_prop))).gmul smoothAt_const

@[jet] theorem sw_versor {v : X → ImaginaryQuaternion} (hv : SmoothWithin n v s x) (h : v x ≠ -ImaginaryQuaternion.Z) :
    SmoothWithin n (fun y => versor (v y)) s x :=
  ((sa_versor h).of_le le_top).comp_smoothWithin hv

end Sp1

namespace ImaginaryQuaternion

@[jet] theorem sw_coord {f : X → ImaginaryQuaternion} (h : SmoothWithin n f s x) (i : Fin 3) :
    SmoothWithin n (fun y => f y i) s x :=
  (Smooth.of_contDiff (proj i).contDiff).comp_smoothWithin h

@[jet] theorem sw_ofFun {f : X → Fin 3 → ℝ} (h : SmoothWithin n f s x) :
    SmoothWithin n (fun y => ofFun (f y)) s x := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ImaginaryQuaternion := ⟨⟨ofFun, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact (Smooth.of_contDiff L.toContinuousLinearMap.contDiff).comp_smoothWithin h

@[jet] theorem sw_mk {a b c : X → ℝ} (ha : SmoothWithin n a s x) (hb : SmoothWithin n b s x)
    (hc : SmoothWithin n c s x) :
    SmoothWithin n (fun y => mk (a y) (b y) (c y)) s x := by
  apply sw_ofFun (f := fun y => ![a y, b y, c y])
  apply SmoothWithin.pi
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

end ImaginaryQuaternion

end Yamabe.Monopole

end

end OAI
