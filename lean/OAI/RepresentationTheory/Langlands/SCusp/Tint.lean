module

public import OAI.RepresentationTheory.Langlands.SCusp.Flick
public import OAI.RepresentationTheory.Langlands.SCusp.Signal
import Mathlib.Topology.Algebra.Group.Units

/-!
# A twist character
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n] [DecidableEq n]

variable {t : ℝ} {m : ℤ}

private lemma rim_one (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    Foil t ((1 : Kˣ).val - 1) 0 := by simpa using (Foil.zero (K := K) (t := t))

private lemma rim_mul (ht : 0 < t) {x y : Kˣ} {a b}
    (h : Foil t (x.val - 1) a) (k : Foil t (y.val - 1) b) :
    Foil t ((x*y).val - 1) (a+b) := by
  have p := (h.add k).add ((h.mul k).drop (show t < t+t by linarith))
  rw [add_zero] at p
  convert p using 1
  rw [Units.val_mul]
  ring

private def rim (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (ht : 0 < t) : Subgroup Kˣ where
  carrier := {x | ∃ a, Foil t (x.val - 1) a}
  one_mem' := ⟨_,rim_one K⟩
  mul_mem' := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,rim_mul ht h k⟩
  inv_mem' := by
    rintro x ⟨_,h⟩
    have g := (h.drop ht).add Foil.one
    rw [sub_add_cancel, zero_add] at g
    apply Foil.exists_of_le
    calc
      ‖(x⁻¹).val - 1‖ = ‖x.val - 1‖ := by
        rw [← one_mul ‖_ - 1‖, ← radius_zero K, ← g.sharp one_ne_zero,
          ← norm_mul, mul_sub, Units.mul_inv, mul_one, norm_sub_rev]
      _ ≤ _ := h.le

private def shade {ht : 0 < t} (x : rim K ht) := x.property.choose

private lemma shade_eq {ht : 0 < t} (x : rim K ht) {a}
    (h : Foil t (x.val.val - 1) a) : shade x = a :=
  Foil.unique x.property.choose_spec h

open Filter Topology

lemma extends_shade (p : Pulse (resField K)) (hp : ∀ x, ‖p.ψ x‖ = 1)
    (ht : 0 < t) (z : resField K) :
    ∃ χ : Kˣ →ₜ* ℂˣ, (∀ x, ‖(χ x : ℂ)‖ = 1) ∧
      ∀ (x : Kˣ) a, Foil t (x.val - 1) a → (χ x : ℂ) = p.ψ (z*a) := by
  let sp : rim K ht →* Circle := {
    toFun x := ⟨p.ψ (z*shade x),by change _ ∈ Metric.sphere _ _; simp [hp]⟩
    map_one' := by
      ext
      change p.ψ _ = 1
      rw [shade_eq (1 : rim K ht) (rim_one K), mul_zero,p.zero]
    map_mul' := by
      intro x y
      ext
      change p.ψ _ = p.ψ _ * p.ψ _
      rw [shade_eq (x*y) (rim_mul ht x.property.choose_spec y.property.choose_spec), mul_add, p.add]
      rfl
  }
  obtain ⟨q,hq⟩ := signal _ sp
  let f : Kˣ →* ℂˣ := (Circle.coeHom.comp q).toHomUnits
  have e (x : Kˣ) (a) (h : Foil t (x.val - 1) a) : (f x : ℂ) = p.ψ (z*a) := by
    let y : rim K ht := ⟨x,_,h⟩
    change (q y.val : ℂ) = _
    rw [hq y]
    change p.ψ _ = _
    rw [shade_eq y h]
  have hf : Continuous f := by
    apply continuous_of_continuousAt_one
    have t' := Units.continuous_val.tendsto (1 : Kˣ)
    have ev : f =ᶠ[𝓝 1] (fun _ => 1) := by
      filter_upwards [t' (Metric.ball_mem_nhds _ (radius_pos K t))] with x hx
      apply Units.ext
      rw [Units.val_one,e x _ (Foil.less (by simpa [Metric.mem_ball,dist_eq_norm] using hx)),
        mul_zero,p.zero]
    rw [ContinuousAt,map_one]
    exact tendsto_const_nhds.congr' ev.symm
  exact ⟨⟨f,hf⟩,fun x => Circle.norm_coe (q x),e⟩

end OAI.RepresentationTheory.Langlands.SCusp
