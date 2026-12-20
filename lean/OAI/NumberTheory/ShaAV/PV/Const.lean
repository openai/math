module

public import OAI.NumberTheory.ShaAV.PV.Regular
public import OAI.NumberTheory.ShaAV.PV.Basepoint
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Global regular functions

On an irreducible PV every global regular function is constant.
Multiply on a sufficiently high degree space of forms: a function
nonzero somewhere acts injectively, hence surjectively, so it has to
be nonzero everywhere. Now subtract a constant.
-/

public section
set_option autoImplicit false

namespace SAV.PV

open Filter

attribute [local instance] top

variable (X : PV)

/-- In a saturated degree elements of the space of forms can be multiplied
by regular functions. -/
theorem Saturated.mul_mem {X : PV} {d : ℕ} (h : X.Saturated d) {f : X → ℂ}
    (hf : ∀ x, X.RegAt x f) {g : X → ℂ} (hg : g ∈ X.forms d) :
    f * g ∈ X.forms d := by
  apply h
  intro x
  obtain ⟨n, a, ha, hax, haf⟩ := hf x
  refine ⟨n, a, ha, hax, ?_⟩
  simpa only [mul_comm, mul_assoc, mul_left_comm] using X.mul_mem hg haf


theorem regAt_const (hirr : X.Irred) {f : X → ℂ} (hf : ∀ x, X.RegAt x f)
    (x y : X) : f x = f y := by
  by_contra hxy
  let p := f - fun _ ↦ f y
  have hp (z : X) : X.RegAt z p := (hf z).sub (RegAt.const _)
  have hpOpen : X.IsOpen (Function.support p) :=
    isOpen_iff_mem_nhds.mpr fun z hz ↦ (hp z).eventually_ne hz
  obtain ⟨d, hd⟩ := X.eventually_saturated.exists
  let T : X.forms d →ₗ[ℂ] X.forms d :=
    (LinearMap.mulLeft ℂ p).restrict (fun _ hg ↦ hd.mul_mem hp hg)
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    apply Subtype.ext
    funext z
    change g.val z = 0
    by_contra hz
    obtain ⟨w, hw, hw'⟩ := nonempty_preirreducible_inter hpOpen
      (X.isOpen_support g.property) ⟨x, sub_ne_zero.mpr hxy⟩ ⟨z, hz⟩
    exact mul_ne_zero hw hw' (congrArg (·.val w) hg)
  let b : X.forms d := ⟨X.var (X.lead y) ^ d,
    by simpa only [one_mul] using X.pow_mem (X.var_mem (X.lead y)) d⟩
  obtain ⟨g, hg⟩ := LinearMap.surjective_of_injective inj b
  have he : (f y - f y) * g.val y = (X.var (X.lead y) ^ d) y :=
    congrArg (·.val y) hg
  simp [var] at he

theorem saturated_zero (hirr : X.Irred) : X.Saturated 0 := by
  intro f hf
  have hr (x : X) : X.RegAt x f := by
    obtain ⟨n, g, hg, hgx, hfg⟩ := hf x
    exact ⟨n, g, hg, hgx, by rwa [mul_comm, ← zero_add n]⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rw [show f = fun _ ↦ f x from funext fun y ↦ X.regAt_const hirr hr y x]
  exact X.const_mem _

end SAV.PV
