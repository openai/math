module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic
import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Tame translates and the weight change principle

`moves p` = operators on packets given by integral linear combinations
(of coefficients measured p-adically) of tame actions. `Lattice`:
if a tame integral operator kills all residual weight-2 vectors at
a level of p-depth b≥2, then on residual packet vectors there (in any
weight and twist) it can only have eigenvalues divisible by p^b.
The operator is not assumed to preserve the level.

`Lattice` is an assembly node used by weight interpolation, to be
proved using modular symbols and the fact that their weight action
is trivial modulo p^b at this level.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Filter Topology
open Nat (Primes)

namespace Pat.Weight

open MonoidAlgebra

abbrev Op := ℂ[GLAd]

open scoped Pointwise in
def tame (p : Primes) : Subalgebra ℂ Op where
  carrier := {z | ∀ g, g p ≠ 1 → z.coeff g = 0}
  add_mem' {x y} hx hy g h := by simp [hx g h, hy g h]
  algebraMap_mem' r g h := by
    have : g ≠ 1 := by rintro rfl; exact h rfl
    simp [this]
  mul_mem' {x y} hx hy g h := by
    classical
    by_contra hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp <|
      support_coeff_mul_subset x y (Finsupp.mem_support_iff.mpr hn)
    have ea : a p = 1 := by_contra fun h => Finsupp.mem_support_iff.mp ha (hx a h)
    have eb : b p = 1 := by_contra fun h => Finsupp.mem_support_iff.mp hb (hy b h)
    exact h (show a p * b p = 1 by rw [ea, eb, mul_one])

def intOps (p : Primes) : Subring Op where
  carrier := {z | ∀ g, Integral p (z.coeff g)}
  zero_mem' := by simp
  add_mem' {x y} hx hy g := by
    rw [coeff_add, Finsupp.add_apply]
    exact (hx g).add (hy g)
  neg_mem' {x} hx g := by
    rw [coeff_neg, Finsupp.neg_apply]
    exact (hx g).neg
  one_mem' g := by
    classical
    rw [one_def, coeff_single, Finsupp.single_apply]
    split <;> simp
  mul_mem' {x y} hx hy g := by
    rw [coeff_mul_apply_left]
    exact Integral.sum fun _ _ => (hx _).mul (hy _)

def moves (p : Primes) : Subring Op :=
  (tame p).toSubring ⊓ intOps p

variable {p q : Primes}

lemma mem_tame {z : Op} :
    z ∈ tame p ↔ ∀ g, g p ≠ 1 → z.coeff g = 0 := Iff.rfl

lemma mem_moves {z : Op} :
    z ∈ moves p ↔ z ∈ tame p ∧ ∀ g, Integral p (z.coeff g) := Iff.rfl

lemma of_mem_moves {g : GLAd} (h : g p = 1) : of ℂ _ g ∈ moves p := by
  classical
  simp only [mem_moves, mem_tame, of_apply, coeff_single, Finsupp.single_apply]
  constructor
  · intro a ha
    split
    · subst a; contradiction
    · rfl
  · intro a
    split <;> simp

lemma smul_mem_moves {c : ℂ} (hc : Integral p c) {z : Op} (hz : z ∈ moves p) :
    c • z ∈ moves p := by
  exact ⟨(tame p).smul_mem hz.1 _, fun g => hc.mul (hz.2 g)⟩

lemma eventually_mem_moves {z : Op} (hz : z ∈ tame p) :
    ∀ᶠ n : ℕ in atTop, (p : ℂ)^n • z ∈ moves p := by
  have : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.range z.coeff, Integral p ((p : ℂ)^n * x) := by
    rw [eventually_all_finite z.coeff.finite_range]
    intro x _
    simp only [Integral, map_mul, map_pow, pnorm_prime]
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by exact_mod_cast p.prop.one_lt))
    exact (this.mul_const _).eventually (ge_mem_nhds (by simp))
  exact this.mono fun _ h => ⟨(tame p).smul_mem hz _, fun g => h _ (Set.mem_range_self _)⟩

section Push

variable {G H : Type} [Group G] [Group H]

abbrev push (i : H →* G) : ℂ[H] →ₐ[ℂ] ℂ[G] :=
  mapDomainAlgHom ℂ ℂ i

lemma push_of (i : H →* G) (x : H) : push i (of ℂ _ x) = of ℂ _ (i x) :=
  mapDomain_single

/-- Action via the group algebra. -/
abbrev act (π : Rep.{0} ℂ G) := π.ρ.asAlgebraHom

lemma act_of (π : Rep.{0} ℂ G) (x : G) : act π (of ℂ _ x) = π.ρ x :=
  Representation.asAlgebraHom_of ..

lemma act_push (π : Rep.{0} ℂ G) (i : H →* G) (z : ℂ[H]) :
    act π (push i z) = act (π.pull i) z := by
  induction z using MonoidAlgebra.induction_on with
  | of g => rw [push_of, act_of, act_of]; rfl
  | add x y i j => rw [map_add, map_add, map_add, i, j]
  | smul c x i => rw [map_smul, map_smul, map_smul, i]

lemma push_local (hne : q ≠ p) (z : ℂ[GLq q]) :
    push (GLAd.single q) z ∈ tame p := by
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    rw [push_of]
    exact (of_mem_moves (R.single_ne _ hne.symm g)).1
  | add x y i j => rw [map_add]; exact add_mem i j
  | smul c x i => rw [map_smul]; exact (tame p).smul_mem i _

end Push

def locOp (g : GLq q) : Op := of ℂ _ (GLAd.single q g)

lemma act_locOp (π : Rep.{0} ℂ GLAd) (g : GLq q) :
    act π (locOp g) = (π.pull (GLAd.single q)).ρ g := act_of ..

lemma locOp_mem (hne : q ≠ p) (g : GLq q) : locOp g ∈ moves p :=
  of_mem_moves (R.single_ne _ hne.symm _)

open GLq in
def TOp (q : Primes) : Op :=
  (∑ j : Fin q, locOp (n q j.val * a q (πq q))) + locOp (d q (πq q))

lemma act_TOp (π : Rep.{0} ℂ GLAd) (q : Primes) :
    act π (TOp q) = GLq.T (π.pull (GLAd.single q)) := by
  simp only [TOp, map_add, map_sum, act_locOp]
  rfl

lemma TOp_mem (hne : q ≠ p) : TOp q ∈ moves p :=
  add_mem (sum_mem fun _ _ => locOp_mem hne _) (locOp_mem hne _)

abbrev two (f : NF 0) : Entry := ⟨0, 0, f⟩

/-- Mod p-power comparison of weights. -/
class Lattice : Prop where
  small {p : Primes} {ρ : Res p} {e : Entry} (hρ : ρ.Good) (he : e.Residual ρ)
    {b : ℕ} (hb : 2 ≤ b) {K : Subgroup GLAd} (ho : K.IsCO) (hd : K ≤ GLAd.Kp (p.val ^ b))
    {z : Op} (hz : z ∈ moves p)
    (h : ∀ f : NF 0, (two f).Residual ρ → ∀ x ∈ (two f).gl.Fixed K, act (two f).gl z x = 0)
    {x : e.gl} (hne : x ≠ 0) (hx : x ∈ e.gl.Fixed K)
    {c : ℂ} (hc : act e.gl z x = c • x) :
    pnorm p c ≤ (p : ℝ)⁻¹ ^ b


end Pat.Weight
end OAI.NumberTheory.Transcendence.Modularity
