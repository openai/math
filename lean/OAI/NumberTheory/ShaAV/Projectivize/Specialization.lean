module

public import OAI.NumberTheory.ShaAV.Projectivize.FunctionField
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Specialization calculus
-/

@[expose] public section

noncomputable section

namespace SAV.Projectivize.Chart

open Filter Topology MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable (B : Chart G)

lemma sp_zero {u : B.K} (h : ∀ᶠ x in B.generic, B.Sp x u 0) : u = 0 :=
  B.sp_ext (h.mono fun _ h => ⟨_, h, .zero⟩)

lemma generic_sp_ne {u : B.K} (hu : u ≠ 0) :
    ∀ᶠ x in B.generic, ∃ a, B.Sp x u a ∧ a ≠ 0 := by
  filter_upwards [B.generic_sp u, B.generic_sp u⁻¹] with x ha hb
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have h := ha.mul hb
  rw [mul_inv_cancel₀ hu] at h
  exact ⟨a, ha, left_ne_zero_of_mul ((h.unique .one).symm ▸ one_ne_zero)⟩

/-- The local ring as a subring of the function field. -/
def O (x : G) : Subalgebra ℂ B.K where
  carrier := {u | ∃ a, B.Sp x u a}
  algebraMap_mem' a := ⟨_, .const a⟩
  add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.add g⟩
  mul_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.mul g⟩

namespace Sp

variable {B} {x : G} {u : B.K} {a : ℂ}

lemma mem (hu : B.Sp x u a) : u ∈ B.O x := ⟨_, hu⟩

lemma eventually (hu : B.Sp x u a) : ∀ᶠ y in 𝓝 x, ∃ z, B.Sp y u z := by
  obtain ⟨f, -, h⟩ := hu.local_reg
  exact h.mono fun _ h => ⟨_, h⟩

lemma eventually_ne (hu : B.Sp x u a) (ha : a ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ z, B.Sp y u z ∧ z ≠ 0 := by
  obtain ⟨f, hf, h⟩ := hu.local_reg
  filter_upwards [h, hf.eventually_ne ((hu.unique h.self_of_nhds) ▸ ha)] with y h hn
  exact ⟨_, h, hn⟩

lemma sum {ι : Type*} (s : Finset ι) {f : ι → B.K} {g : ι → ℂ}
    (h : ∀ i, B.Sp x (f i) (g i)) : B.Sp x (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

lemma poly {ι : Type*} {f : ι → B.K} {g : ι → ℂ} (h : ∀ i, B.Sp x (f i) (g i))
    (p : MvPolynomial ι ℂ) : B.Sp x (aeval f p) (eval g p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eval_C]; exact .const a
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, eval_X]; exact hp.mul (h i)

end Sp

/-- Generic coordinates. -/
def coord (i : B.ι) : B.K := B.germ (fun x => B.c x i)

lemma sp_coord {x : G} (hx : x ∈ B.U) (i : B.ι) : B.Sp x (B.coord i) (B.c x i) :=
  (B.reg_c hx i).sp

lemma sp_coord_poly {x : G} (hx : x ∈ B.U) (p : MvPolynomial B.ι ℂ) :
    B.Sp x (aeval B.coord p) (eval (B.c x) p) :=
  .poly (B.sp_coord hx) p

lemma frac_local {x : G} (hx : x ∈ B.U) {u : B.K} (hu : u ∈ B.O x) :
    ∃ p q : MvPolynomial B.ι ℂ, eval (B.c x) q ≠ 0 ∧
      aeval B.coord q * u = aeval B.coord p := by
  obtain ⟨_, hu⟩ := hu
  obtain ⟨f, hf, hs⟩ := hu.local_reg
  obtain ⟨p, q, hq, e⟩ := hf.frac hx
  refine ⟨p, q, hq, B.sp_ext ?_⟩
  simp only [poly_apply] at e
  filter_upwards [B.generic_U, B.gen hs, B.gen e] with y hy hs e
  exact ⟨_, (B.sp_coord_poly hy q).mul hs, e.symm ▸ B.sp_coord_poly hy p⟩

lemma frac (u : B.K) :
    ∃ p q : MvPolynomial B.ι ℂ, aeval B.coord q ≠ 0 ∧
      aeval B.coord q * u = aeval B.coord p := by
  obtain ⟨x, hx, hu⟩ := (B.generic_U.and (B.generic_sp u)).exists
  obtain ⟨p, q, hq, e⟩ := B.frac_local hx hu
  exact ⟨p, q, (B.sp_coord_poly hx q).ne hq, e⟩

end SAV.Projectivize.Chart
