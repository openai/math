module

public import OAI.NumberTheory.Langlands.Hyper.Grade
public import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Projection operators by interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

namespace Grade

open Filter

variable {k : Type} [Field k] [CharZero k] {V W : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

lemma pow_injective : Function.Injective fun i : ℤ => (2 : k) ^ i := by
  intro i j h
  apply zpow_right_injective₀ (show (0:ℚ) < 2 from by decide) (by decide)
  apply_fun (fun x : ℚ => (x : k))
  · simpa using h
  · exact Rat.cast_injective

variable (g : Grade k V)

lemma exists_interpolator (i : ℤ) (s : Finset ℤ) :
    ∃ p ∈ Submodule.span k (Set.range g.scale),
      (∀ x, g.Homog i x → p x = x) ∧
      (∀ j ∈ s, j ≠ i → ∀ x, g.Homog j x → p x = 0) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨_, Submodule.subset_span ⟨1,rfl⟩, by simp, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨p, hp, hp1, hp2⟩ := ih
    by_cases h : j = i
    · subst j
      exact ⟨p, hp, hp1, fun j hj h => hp2 _ ((Finset.mem_insert.mp hj).resolve_left h) h⟩
    let t : kˣ := Units.mk0 2 (by exact_mod_cast (by decide : (2:ℕ) ≠ 0))
    have hj : (t : k) ^ i - (t : k) ^ j ≠ 0 :=
      sub_ne_zero.mpr (pow_injective.ne (Ne.symm h))
    have hm : p ∘ₗ g.scale t ∈ Submodule.span k (Set.range g.scale) := by
      clear hp1 hp2
      induction hp using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨u, rfl⟩ := hx
        apply Submodule.subset_span
        exact ⟨u*t, LinearMap.ext (g.scale_mul _ _)⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul _ _ _ ha => exact Submodule.smul_mem _ _ ha
    refine ⟨((t:k)^i - (t:k)^j)⁻¹ • (p ∘ₗ g.scale t - (t:k)^j • p),
      Submodule.smul_mem _ _ (Submodule.sub_mem _ hm (Submodule.smul_mem _ _ hp)), ?_, ?_⟩
    · intro x hx
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        hx t, map_smul, hp1 _ hx, ← sub_smul, inv_smul_smul₀ hj]
    · intro l hl hne x hx
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, hx t, map_smul]
      rcases Finset.mem_insert.mp hl with rfl|hl
      · simp
      · simp [hp2 l hl hne _ hx]


private def interp (i : ℤ) (s : Finset ℤ) : V →ₗ[k] V := (g.exists_interpolator i s).choose

private lemma interp_homog (i j : ℤ) (x : V) (hx : g.Homog j x) :
    ∀ᶠ s in atTop, g.interp i s x = if i = j then x else 0 := by
  filter_upwards [eventually_ge_atTop ({j} : Finset ℤ)] with s hs
  split
  · subst j
    exact (g.exists_interpolator i s).choose_spec.2.1 _ hx
  · rename_i h
    exact (g.exists_interpolator i s).choose_spec.2.2 j
      (hs (Finset.mem_singleton_self _)) (Ne.symm h) _ hx

lemma exists_proj (i : ℤ) :
    ∃ p : V →ₗ[k] V, ∀ j x, g.Homog j x → p x = if i = j then x else 0 := by
  have : ∀ x, ∃ y, ∀ᶠ s in atTop, g.interp i s x = y := by
    intro x
    induction x using g.induction with
    | homog _ _ hx => exact ⟨_, g.interp_homog _ _ _ hx⟩
    | add _ _ hx hy =>
      obtain ⟨x, hx⟩ := hx
      obtain ⟨y, hy⟩ := hy
      refine ⟨x + y, ?_⟩
      filter_upwards [hx, hy] with s hx hy
      rw [map_add, hx, hy]
  choose p hp using this
  let q : V →ₗ[k] V :=
    { toFun := p
      map_add' := fun x y => by
        obtain ⟨_, h₀, h₁, h₂⟩ := ((hp (x+y)).and ((hp x).and (hp y))).exists
        rw [← h₀, ← h₁, ← h₂, map_add]
      map_smul' := fun r x => by
        obtain ⟨_, h₀, h₁⟩ := ((hp (r • x)).and (hp x)).exists
        rw [← h₀, ← h₁, map_smul, RingHom.id_apply] }
  refine ⟨q, fun j x hx => ?_⟩
  obtain ⟨_, h₀, h₁⟩ := ((hp x).and (g.interp_homog i j x hx)).exists
  exact h₀.symm.trans h₁

/-- Projection onto one degree. -/
def proj (i : ℤ) : V →ₗ[k] V := (g.exists_proj i).choose

variable {g} {i j : ℤ} {x : V}

lemma Homog.proj_eq (hx : g.Homog j x) (i : ℤ) :
    g.proj i x = if i = j then x else 0 := (g.exists_proj i).choose_spec j x hx

lemma Homog.proj_self (hx : g.Homog i x) : g.proj i x = x := by rw [hx.proj_eq, ite_eq_left rfl]

lemma homog_proj (g : Grade k V) (i : ℤ) (x : V) : g.Homog i (g.proj i x) := by
  induction x using g.induction with
  | homog j x hx => rw [hx.proj_eq]; split <;> simp_all
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

lemma Homog.zero_of_ne (hx : g.Homog i x) (hx' : g.Homog j x) (h : i ≠ j) : x = 0 := by
  rw [← hx.proj_self, hx'.proj_eq, ite_eq_right h]

variable {h : Grade k W} {f : V →ₗ[k] W} {m : ℤ}

lemma Degree.proj (hf : g.Degree h m f) (i : ℤ) (x : V) :
    h.proj (i+m) (f x) = f (g.proj i x) := by
  induction x using g.induction with
  | homog j x hx =>
    rw [(hf.homog hx).proj_eq, hx.proj_eq]
    by_cases he : i = j <;> simp [he]
  | add _ _ hx hy => simp only [map_add, hx, hy]

lemma Degree.proj_zero (hf : g.Degree h 0 f) (i : ℤ) (x : V) :
    h.proj i (f x) = f (g.proj i x) := by simpa only [add_zero] using hf.proj i x

variable (g)

private lemma sum_eventually (x : V) :
    ∀ᶠ s in (atTop : Filter (Finset ℤ)), ∑ i ∈ s, g.proj i x = x := by
  induction x using g.induction with
  | homog j x hx =>
    filter_upwards [eventually_ge_atTop ({j} : Finset ℤ)] with s hs
    have : j ∈ s := hs (Finset.mem_singleton_self _)
    rw [Finset.sum_eq_single_of_mem _ this, hx.proj_self]
    intro i _ h; rw [hx.proj_eq, ite_eq_right h]
  | add _ _ hx hy =>
    filter_upwards [hx, hy] with s hx hy
    simp only [map_add, Finset.sum_add_distrib, hx, hy]

lemma decomposition (x : V) : ∃ s : Finset ℤ, ∑ i ∈ s, g.proj i x = x :=
  (g.sum_eventually x).exists

lemma proj_ext {x y : V} (h : ∀ i, g.proj i x = g.proj i y) : x = y := by
  obtain ⟨_, hx, hy⟩ := ((g.sum_eventually x).and (g.sum_eventually y)).exists
  simp only [h, hy] at hx
  exact hx.symm

lemma proj_mem (S : Submodule k V) (hs : ∀ t, ∀ x ∈ S, g.scale t x ∈ S)
    (hx : x ∈ S) (i : ℤ) : g.proj i x ∈ S := by
  obtain ⟨s, h⟩ := g.decomposition x
  obtain ⟨p, hp, hp₁, hp₂⟩ := g.exists_interpolator i s
  have : g.proj i x = p x := by
    rw [← h, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he := g.homog_proj j x
    rw [he.proj_eq]
    split
    · subst j; exact (hp₁ _ he).symm
    · next h => exact (hp₂ j hj (Ne.symm h) _ he).symm
  rw [this]
  clear this hp₁ hp₂
  induction hp using Submodule.span_induction with
  | mem _ he => obtain ⟨_, rfl⟩ := he; exact hs _ _ hx
  | zero => exact S.zero_mem
  | add _ _ _ _ ha hb => exact S.add_mem ha hb
  | smul _ _ _ ha => exact S.smul_mem _ ha

end Grade

end OAI.NumberTheory.Langlands.Hyper
