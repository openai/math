module

public import OAI.NumberTheory.ShaAV.PV.Morphisms
import OAI.NumberTheory.ShaAV.PV.Proper
import OAI.NumberTheory.ShaAV.PV.Proj

/-!
# Descent of square roots

On a variety, a square root of a unit which is regular after pullback by a proper
surjection is regular.

Indeed properness gives an equation vanishing on the graph but not at the opposite
root. Reduce to an equation of degree 1, which exhibits the root as a ratio of regular
functions with denominator locally nonzero.
-/

public section

namespace SAV.PV

open Filter

local notation "P¹" => proj (Fin 2)
variable {X Y : PV} {φ : Y → X} {x : X} {f : X → ℂ}

private theorem affine_value (t : ℂ) : P¹.aff (affine t) 0 1 = t := div_one t

private theorem graph_separate (r : Y.Reg X φ) (hsur : Function.Surjective φ)
    (h : ∀ y, φ y = x → Y.RegAt y (f ∘ φ)) {c : ℂ} (hne : c ≠ f x) :
    ∃ d p, p ∈ (X.prod P¹).forms d ∧ p (x, affine c) ≠ 0 ∧
      ∀ z, p (z, affine (f z)) = 0 := by
  letI : TopologicalSpace (X × P¹) := (X.prod P¹).top
  letI : TopologicalSpace (Y × P¹) := (Y.prod P¹).top
  let α : Y × P¹ → X × P¹ := fun q ↦ (φ q.1, q.2)
  let g : Y × P¹ → ℂ := fun q ↦ P¹.aff q.2 0 1 - f (φ q.1)
  have him : (X.prod P¹).IsClosed (α '' closure {q | g q = 0}) :=
    ((r.comp (Y.reg_fst P¹)).pair (Y.reg_snd P¹)).isClosed_image isClosed_closure
  have hnot : (x, affine c) ∉ α '' closure {q | g q = 0} := by
    rintro ⟨⟨y, u⟩, hu, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have rg : (Y.prod P¹).RegAt (y, affine c) g :=
      ((P¹.regAt_aff one_ne_zero 1).comp (Y.reg_snd P¹)).sub
        ((h y rfl).comp (f := f ∘ φ) (Y.reg_fst P¹))
    have hg : g (y, affine c) ≠ 0 :=
      sub_ne_zero.mpr ((affine_value c).trans_ne hne)
    exact mem_closure_iff_frequently.mp hu (rg.eventually_ne hg)
  obtain ⟨d, p, hp, hpx, hsub⟩ := (X.prod P¹).mem_nhds.mp (him.isOpen_compl.mem_nhds hnot)
  refine ⟨d, p, hp, hpx, fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hsur z
  by_contra hpy
  exact hsub hpy ⟨(y, _), subset_closure (sub_eq_zero.mpr (affine_value _)), rfl⟩

private theorem reduce_sq (hf : X.RegAt x (f ^ 2)) {i : X.ι} (hi : X.coord x i ≠ 0)
    {d : ℕ} {p : X × P¹ → ℂ} (hp : p ∈ (X.prod P¹).forms d) :
    ∃ a b, X.RegAt x a ∧ X.RegAt x b ∧ ∀ z t, t ^ 2 = (f z) ^ 2 →
      p (z, affine t) / X.coord z i ^ d = a z + b z * t := by
  revert d p
  refine @form_induction (X.prod P¹) _ ?_ ?_ ?_ ?_ ?_
  · intro c
    exact ⟨_, _, .const c, .zero, by simp⟩
  · intro l
    obtain ⟨⟨j, k⟩, rfl⟩ := toLex.surjective l
    change Fin 2 at k
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · refine ⟨_, _, X.regAt_aff hi j, .zero, fun z t _ ↦ ?_⟩
      change X.coord z j * 1 / _ = _
      simp [aff]
    · refine ⟨_, _, .zero, X.regAt_aff hi j, fun z t _ ↦ ?_⟩
      change X.coord z j * t / _ = _
      simp [aff, div_mul_eq_mul_div]
  · intro d
    exact ⟨_, _, .zero, .zero, by simp⟩
  · rintro d p q ⟨a, b, ra, rb, h⟩ ⟨a', b', ra', rb', h'⟩
    refine ⟨_, _, ra.add ra', rb.add rb', fun z t ht ↦ ?_⟩
    rw [Pi.add_apply, add_div, h z t ht, h' z t ht, Pi.add_apply, Pi.add_apply]
    ring
  · rintro d e p q ⟨a, b, ra, rb, h⟩ ⟨a', b', ra', rb', h'⟩
    refine ⟨_, _, (ra.mul ra').add ((rb.mul rb').mul hf), (ra.mul rb').add (rb.mul ra'),
      fun z t ht ↦ ?_⟩
    rw [Pi.mul_apply, pow_add, ← div_mul_div_comm, h z t ht, h' z t ht]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← ht]
    ring

/-- A square root of a local unit which is regular after proper surjective pullback
is regular. Only regularity at points of the fiber is needed. -/
theorem regAt_of_sq_of_comp (r : Y.Reg X φ) (hsur : Function.Surjective φ)
    (hne : f x ≠ 0) (hf : X.RegAt x (f ^ 2)) (h : ∀ y, φ y = x → Y.RegAt y (f ∘ φ)) :
    X.RegAt x f := by
  obtain ⟨d, p, hp, hpx, he⟩ := graph_separate r hsur h (neg_ne_self.mpr hne)
  obtain ⟨a, b, ra, rb, hab⟩ := reduce_sq hf (by simp : X.coord x (X.lead x) ≠ 0) hp
  have hv (z : X) : -a z = b z * f z := by
    apply neg_eq_of_add_eq_zero_right
    rw [← hab z (f z) rfl, he, zero_div]
  have hb : b x ≠ 0 := by
    intro hz
    have ha : a x = 0 := by simpa [hz] using hv x
    exact hpx (by simpa [hz, ha] using hab x (-f x) (neg_sq _))
  refine (ra.neg.div rb hb).congr ?_
  filter_upwards [rb.eventually_ne hb] with z hz
  rw [Pi.div_apply, Pi.neg_apply, hv, mul_div_cancel_left₀ _ hz]

end SAV.PV
