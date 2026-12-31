module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Dimension scales

Positive sequences modulo ratio tending to one, forming
a commutative monoid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Row.Ultra

open Filter Topology

variable {I : Type*} (U : UFrame I)

def positiveMonoid : Submonoid ℝ where
  carrier := Set.Ioi 0
  one_mem' := (zero_lt_one : (0 : ℝ) < 1)
  mul_mem' {x y} h k := (show (0 : ℝ) < x * y from mul_pos h k)

abbrev Pos : Type := positiveMonoid
abbrev Sizes (I : Type*) := I → Pos


lemma size_pos (s : Sizes I) (i : I) : 0 < (s i : ℝ) := (s i).property

lemma size_ne (s : Sizes I) (i : I) : (s i : ℝ) ≠ 0 := (size_pos ..).ne'

def scaleCon : Con (Sizes I) where
  r s t := Tendsto (fun i => (s i : ℝ) / t i) U.f (𝓝 1)
  iseqv := by
    constructor
    · intro s
      simp only [div_self (size_ne s _)]
      exact tendsto_const_nhds
    · intro s t h
      simpa only [inv_one, inv_div] using h.inv₀ one_ne_zero
    · intro s t u h k
      simpa only [div_mul_div_cancel₀ (size_ne t _), one_mul] using h.mul k
  mul' := by
    intro s t u v h k
    simpa only [Pi.mul_apply, Submonoid.coe_mul, ← div_mul_div_comm, one_mul] using h.mul k

abbrev Scale := (scaleCon U).Quotient
def scale : Sizes I →* Scale U := (scaleCon U).mk'

theorem scale_surj : Function.Surjective (scale U) := Con.mk'_surjective

theorem scale_eq {s t : Sizes I} :
    scale U s = scale U t ↔ Tendsto (fun i => (s i : ℝ) / t i) U.f (𝓝 1) :=
  (scaleCon U).eq

namespace Scale
variable {U} {d d' : Scale U} {f g : I → ℝ} {x y : ℝ}

/-- Convergence after dividing by the indicated scale. -/
def Lim (d : Scale U) (f : I → ℝ) (x : ℝ) : Prop :=
  ∀ s : Sizes I, scale U s = d → Tendsto (fun i => f i / s i) U.f (𝓝 x)

theorem lim_iff {s : Sizes I} :
    (scale U s).Lim f x ↔ Tendsto (fun i => f i / s i) U.f (𝓝 x) := by
  refine ⟨fun h => h s rfl, fun h t ht => ?_⟩
  simpa only [div_mul_div_cancel₀ (size_ne s _), mul_one] using h.mul ((scale_eq U).mp ht.symm)

theorem lim_one_iff : (1 : Scale U).Lim f x ↔ Tendsto f U.f (𝓝 x) := by
  simpa using lim_iff (U := U) (s := 1) (f := f) (x := x)

theorem Lim.unique (h : d.Lim f x) (k : d.Lim f y) : x = y := by
  obtain ⟨s, rfl⟩ := scale_surj U d
  exact tendsto_nhds_unique (h s rfl) (k s rfl)

theorem Lim.congr (h : d.Lim f x) (e : f =ᶠ[U.f] g) : d.Lim g x :=
  fun s hs => (h s hs).congr' (e.div .rfl)

theorem Lim.add (h : d.Lim f x) (k : d.Lim g y) :
    d.Lim (fun i => f i + g i) (x + y) := by
  intro s hs
  simpa only [add_div] using (h s hs).add (k s hs)

theorem Lim.mul (h : d.Lim f x) (k : d'.Lim g y) :
    Lim (d * d') (fun i => f i * g i) (x * y) := by
  obtain ⟨s, rfl⟩ := scale_surj U d
  obtain ⟨t, rfl⟩ := scale_surj U d'
  rw [← map_mul, lim_iff]
  simpa only [div_mul_div_comm, Pi.mul_apply, Submonoid.coe_mul] using (h s rfl).mul (k t rfl)

theorem Lim.ratio (h : d.Lim f x) (k : d.Lim g y) (hy : y ≠ 0) :
    Tendsto (fun i => f i / g i) U.f (𝓝 (x / y)) := by
  obtain ⟨s, rfl⟩ := scale_surj U d
  apply ((h s rfl).div (k s rfl) hy).congr
  intro i
  exact div_div_div_cancel_right₀ (size_ne s i) _ _

theorem Lim.scale_unique (h : d.Lim f x) (k : d'.Lim f x) (hx : x ≠ 0) :
    d = d' := by
  obtain ⟨s, rfl⟩ := scale_surj U d
  obtain ⟨t, rfl⟩ := scale_surj U d'
  rw [scale_eq, ← div_self hx]
  refine ((k t rfl).div (h s rfl) hx).congr' ?_
  filter_upwards [(h s rfl).eventually_ne hx] with i hi
  simp only [Pi.div_apply]
  rw [← inv_div (t i : ℝ) (f i), ← inv_div (s i : ℝ) (f i),
    inv_div_inv, div_div_div_cancel_right₀ (div_ne_zero_iff.mp hi).1]

theorem lim_exists (hf : ∀ i, 0 < f i) (hx : 0 < x) :
    ∃ d : Scale U, d.Lim f x := by
  refine ⟨scale U (fun i => ⟨f i / x, div_pos (hf i) hx⟩), lim_iff.mpr ?_⟩
  change Tendsto (fun i => f i / (f i / x)) _ _
  simp [div_div_cancel₀ (hf _).ne']

end Scale
end OAI.NumberTheory.Langlands.Row.Ultra
