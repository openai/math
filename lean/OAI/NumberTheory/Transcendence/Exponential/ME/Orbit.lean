module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Seed
public import OAI.NumberTheory.Transcendence.Exponential.ME.Geometry
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! # Galois orbit of a high Hecke neighbor

For a seed and a positive n, consider the Galois orbit of the Hecke
tuple at the high neighbor, over the (fixed) field of definition of
the seed data. Here "Galois" can simply use all automorphisms of ℂ.

Orbit elements are realized by other Hecke neighbors. Crucially, distinct
orbit elements, even across varying n, always have distinct j-values.
We will not need any lower bound on orbit size.

Also gives a Liouville inequality (with degree bounded by a constant
times orbit size), to apply later to suitably normalized Taylor jets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

variable {x : ℂ}

local notation "Aut" => ℂ ≃ₐ[ℚ] ℂ

open Set

lemma finite_gal (hx : x ∈ qbar) : (range fun σ : Aut => σ x).Finite :=
  ((minpoly ℚ x).rootSet_finite ℂ).subset (by
    rintro _ ⟨σ, rfl⟩
    exact Polynomial.mem_rootSet.mpr
      ⟨minpoly.ne_zero (mem_algebraicClosure_iff.mp hx).isIntegral,
        minpoly.aeval_algHom ℚ σ.toAlgHom x⟩)

private lemma fixed_int (hx : x ≠ 0) (hi : IsIntegral ℤ x)
    (h : ∀ σ : Aut, σ x = x) : 1 ≤ ‖x‖ := by
  obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp ((Fields.fixed_iff ℚ x).mp h)
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (B := ℂ)).mp hi)
  have hn : n ≠ 0 := by rintro rfl; simp at hx
  simp
  exact_mod_cast Int.one_le_abs hn

lemma product_bound (hx : x ≠ 0) (hi : IsIntegral ℤ x)
    {s : Finset ℂ} (hs : ∀ σ : Aut, σ x ∈ s)
    {B : ℝ} (hB : 1 ≤ B) (h : ∀ σ : Aut, ‖σ x‖ ≤ B) :
    1 ≤ ‖x‖ * B ^ s.card := by
  classical
  let t := (finite_gal (int_alg hi)).toFinset
  have mem {y} : y ∈ t ↔ ∃ σ : Aut, σ x = y := Set.Finite.mem_toFinset _
  have stable (σ : Aut) y (hy : y ∈ t) : σ y ∈ t := by
    obtain ⟨τ, rfl⟩ := mem.mp hy
    exact mem.mpr ⟨σ * τ, rfl⟩

  have hlow : 1 ≤ ‖∏ y ∈ t, y‖ := by
    refine fixed_int (Finset.prod_ne_zero_iff.mpr ?_) ?_ (fun σ => ?_)
    · intro y hy
      obtain ⟨σ, rfl⟩ := mem.mp hy
      exact (map_ne_zero σ).mpr hx
    · change _ ∈ integralClosure ℤ ℂ
      apply prod_mem
      intro y hy
      obtain ⟨σ, rfl⟩ := mem.mp hy
      exact hi.map σ
    · rw [map_prod]
      exact Finset.prod_bij' (fun y _ => σ y) (fun y _ => σ.symm y)
        (stable σ) (stable σ.symm) (by simp) (by simp) (fun _ _ => rfl)

  refine hlow.trans ?_
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (mem.mpr ⟨1, rfl⟩)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
  calc
    _ ≤ ∏ _y ∈ t.erase x, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (by
      intro y hy
      obtain ⟨σ, rfl⟩ := mem.mp (Finset.mem_of_mem_erase hy)
      exact h σ)
    _ ≤ _ := by
      rw [Finset.prod_const]
      refine pow_le_pow_right₀ hB (Finset.card_le_card ?_)
      intro y hy
      obtain ⟨σ, rfl⟩ := mem.mp (Finset.mem_of_mem_erase hy)
      exact hs σ

namespace Seed

variable {θ : ℂ} (S : Seed θ)

structure Fixes (σ : Aut) : Prop where
  base : Point.Matches σ S.base S.base
  x : σ S.x = S.x
  y : σ S.y = S.y

lemma fixes_one : S.Fixes 1 := ⟨⟨rfl, rfl⟩, rfl, rfl⟩

lemma Fixes.symm {S : Seed θ} {σ : Aut} (h : S.Fixes σ) : S.Fixes σ.symm :=
  ⟨⟨(σ.symm_apply_eq.mpr h.base.A.symm), (σ.symm_apply_eq.mpr h.base.B.symm)⟩,
    σ.symm_apply_eq.mpr h.x.symm, σ.symm_apply_eq.mpr h.y.symm⟩

lemma exists_reps : ∃ s : Finset (Aut), ∀ σ : Aut, ∃ τ ∈ s, S.Fixes (τ.symm * σ) := by
  let f (σ : Aut) := (σ S.base.A, σ S.base.B, σ S.x, σ S.y)
  have hf : (range f).Finite :=
    ((finite_gal (int_alg S.int.A)).prod
      ((finite_gal (int_alg S.int.B)).prod ((finite_gal S.x_alg).prod
        (finite_gal S.y_alg)))).subset (by
          rintro _ ⟨σ,rfl⟩
          exact ⟨⟨σ, rfl⟩, ⟨σ, rfl⟩, ⟨σ, rfl⟩, ⟨σ, rfl⟩⟩)
  let g := Function.invFun f
  refine ⟨(hf.image g).toFinset, fun σ => ⟨g (f σ), by simp, ?_⟩⟩
  set τ := g (f σ)
  have he : f σ = f τ := (Function.invFun_eq (f := f) ⟨σ, rfl⟩).symm
  simp only [f, Prod.mk.injEq] at he
  exact ⟨⟨τ.symm_apply_eq.mpr he.1, τ.symm_apply_eq.mpr he.2.1⟩,
    τ.symm_apply_eq.mpr he.2.2.1, τ.symm_apply_eq.mpr he.2.2.2⟩

def reps := S.exists_reps.choose

lemma reps_spec (σ : Aut) : ∃ τ ∈ S.reps, S.Fixes (τ.symm * σ) :=
  S.exists_reps.choose_spec σ

variable {n : ℕ}

def highTuple (hn : 0 < n) := S.base.tup (Hecke.high hn)

def set (hn : 0 < n) : Set Tuple := { X | ∃ σ : Aut, S.Fixes σ ∧ σ ∘ S.highTuple hn = X }

lemma sub (hn : 0 < n) : S.set hn ⊆ range (fun g : Hecke n => S.base.tup g) := by
  rintro X ⟨σ, hσ, rfl⟩
  obtain ⟨g, hg⟩ := hσ.base.tuple (Hecke.high hn)
  exact ⟨g, (funext hg).symm⟩

/-- Galois orbit of the high Hecke tuple, fixing seed data. -/
def orbit (hn : 0 < n) : Finset Tuple :=
  ((finite_range _).subset (S.sub hn)).toFinset

lemma mem_orbit {hn : 0 < n} {X : Tuple} :
    X ∈ S.orbit hn ↔ ∃ σ : Aut, S.Fixes σ ∧ σ ∘ S.highTuple hn = X :=
  Set.Finite.mem_toFinset _

lemma orbit_realized {hn : 0 < n} {X : Tuple} (hx : X ∈ S.orbit hn) :
    ∃ g : Hecke n, S.base.tup g = X :=
  S.sub hn (S.mem_orbit.mp hx)

def count (hn : 0 < n) := (S.orbit hn).card

lemma count_pos (hn : 0 < n) : 0 < S.count hn :=
  Finset.card_pos.mpr ⟨S.highTuple hn, S.mem_orbit.mpr ⟨1, S.fixes_one, rfl⟩⟩

lemma count_le (hn : 0 < n) : S.count hn ≤ Fintype.card (Hecke n) := by
  classical
  have : S.orbit hn ⊆ Finset.univ.image (fun g : Hecke n => S.base.tup g) := by
    intro X hx
    simpa using S.orbit_realized hx
  exact (Finset.card_le_card this).trans Finset.card_image_le

open Point

variable {m : ℕ} {hm : 0 < m} {hn : 0 < n} {X Y : Tuple}

private lemma orbit_unique_aux (hx : X ∈ S.orbit hm) (hy : Y ∈ S.orbit hn) (hle : m ≤ n)
    (he : tupleJ X = tupleJ Y) : m = n ∧ X = Y := by
  obtain ⟨σ, hσ, hy⟩ := S.mem_orbit.mp hy
  have hy' : σ.symm ∘ Y = S.highTuple hn := by rw [← hy]; ext i; simp
  obtain ⟨g, hg⟩ := S.orbit_realized hx
  obtain ⟨g', hg'⟩ := hσ.symm.base.tuple g
  have hx' : σ.symm ∘ X = S.base.tup g' := by rw [← hg]; exact funext hg'

  have he' := congrArg σ.symm he
  rw [map_tupleJ, map_tupleJ, hy', hx', highTuple,
    ← step_j S.hs, ← step_j S.hs, step_z, step_z] at he'
  obtain ⟨rfl, heq⟩ := high_unique S.tall hn hle g' he'
  rw [heq] at hx'
  exact ⟨rfl, funext fun i => σ.symm.injective (congrFun (hx'.trans hy'.symm) i)⟩

theorem orbit_unique (hx : X ∈ S.orbit hm) (hy : Y ∈ S.orbit hn)
    (he : tupleJ X = tupleJ Y) : m = n ∧ X = Y := by
  rcases le_total m n with h|h
  · exact S.orbit_unique_aux hx hy h he
  obtain ⟨rfl, rfl⟩ := S.orbit_unique_aux hy hx h he.symm
  exact ⟨rfl, rfl⟩

theorem orbit_product (hn : 0 < n) (f : Tuple → ℂ)
    (hf : ∀ σ : Aut, S.Fixes σ → ∀ X, σ (f X) = f (σ ∘ X))
    (hi : IsIntegral ℤ (f (S.highTuple hn))) (hne : f (S.highTuple hn) ≠ 0)
    {B : ℝ} (hB : 1 ≤ B) (h : ∀ σ : Aut, ‖σ (f (S.highTuple hn))‖ ≤ B) :
    1 ≤ ‖f (S.highTuple hn)‖ * B ^ (S.reps.card * S.count hn) := by
  classical
  let s := (S.reps ×ˢ S.orbit hn).image (fun p => p.1 (f p.2))
  have hs (σ : Aut) : σ (f (S.highTuple hn)) ∈ s := by
    obtain ⟨τ, ht, hf'⟩ := S.reps_spec σ
    refine Finset.mem_image.mpr ⟨(τ, _),
      Finset.mem_product.mpr ⟨ht, S.mem_orbit.mpr ⟨_, hf', rfl⟩⟩, ?_⟩
    exact (congrArg τ (hf _ hf' _).symm).trans (τ.apply_symm_apply _)
  refine (product_bound hne hi hs hB h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [count, ← Finset.card_product]
  exact pow_le_pow_right₀ hB Finset.card_image_le

end Seed
end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
