module
public import OAI.NumberTheory.RankCircuits.Leaf.Prob
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Product law
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Leaf
open Finset
open scoped BigOperators
open scoped Classical

variable {A B C D : Type*}


theorem avg_unif [Fintype A] [Nonempty A] (f : A → ℝ) :
    (unif A).avg f = 𝔼 a, f a := by
  simp only [Prob.avg_eq_sum, mass_unif, Nat.card_eq_fintype_card, ← mul_sum,
    expect_eq_sum_div_card, div_eq_inv_mul, card_univ]

namespace Prob

theorem avg_bind (p : Prob A) (q : A → Prob B) (f : B → ℝ) :
    (p.bind q).avg f = p.avg fun x => (q x).avg f := rfl

theorem mass_bind (p : Prob A) (q : A → Prob B) (b : B) :
    (p.bind q).mass b = p.avg fun x => (q x).mass b := rfl

theorem bind_bind (p : Prob A) (q : A → Prob B) (r : B → Prob C) :
    (p.bind q).bind r = p.bind fun x => (q x).bind r := rfl

theorem map_bind (p : Prob A) (q : A → Prob B) (f : B → C) :
    (p.bind q).map f = p.bind fun x => (q x).map f := rfl

theorem bind_map (p : Prob A) (f : A → B) (q : B → Prob C) :
    (p.map f).bind q = p.bind fun x => q (f x) := rfl

theorem map_congr (p : Prob A) {f g : A → B} (h : ∀ x, f x = g x) :
    p.map f = p.map g := congrArg _ (funext h)

theorem bind_congr (p : Prob A) {f g : A → Prob B} (h : ∀ x, f x = g x) :
    p.bind f = p.bind g := congrArg _ (funext h)


theorem avg_pull {p : Prob A} {g : A → B} {q : Prob B}
    (h : p.map g = q) (f : B → ℝ) : p.avg (fun x => f (g x)) = q.avg f := by
  cases h; rfl

theorem bind_prod [Finite B] (p : Prob A) (q : Prob B)
    (r : A → Prob C) (s : B → Prob D) :
    ((p.prod q).bind fun z => (r z.1).prod (s z.2)) = (p.bind r).prod (q.bind s) := by
  apply ext
  intro f
  simp only [avg_bind, avg_prod]
  exact p.avg_congr fun x => q.avg_comm (r x) _

section
variable {ι : Type*} {α β : ι → Type*} [∀ i, Finite (α i)] [∀ i, Finite (β i)]
variable (p : ∀ i, Prob (α i))

/-- Product law. -/
def pi [Finite ι] : Prob (∀ i, α i) :=
  ofMass (fun x => ∏ᶠ i, (p i).mass (x i)) (by
    intro x
    cases nonempty_fintype ι
    rw [finprod_eq_prod_of_fintype]
    exact prod_nonneg fun i _ => (p i).mass_nonneg _) (by
    cases nonempty_fintype ι
    let (i : ι) := Fintype.ofFinite (α i)
    simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype,
      ← Fintype.prod_sum (fun i => (p i).mass), sum_mass, prod_const_one])

@[simp] theorem mass_pi [Fintype ι] (x : ∀ i, α i) :
    (pi p).mass x = ∏ i, (p i).mass (x i) := by
  rw [pi, mass_ofMass, finprod_eq_prod_of_fintype]


theorem avg_pi [Fintype ι] (f : ∀ i, α i → ℝ) :
    (pi p).avg (fun x => ∏ i, f i (x i)) = ∏ i, (p i).avg (f i) := by
  let (i : ι) := Fintype.ofFinite (α i)
  simp only [avg_eq_sum, Fintype.prod_sum, mass_pi, prod_mul_distrib]

theorem bind_pi [Finite ι] (q : ∀ i, α i → Prob (β i)) :
    ((pi p).bind fun x => pi (fun i => q i (x i))) = pi fun i => (p i).bind (q i) := by
  cases nonempty_fintype ι
  apply mass_ext
  intro y
  simp only [mass_bind, mass_pi]
  exact avg_pi p fun i x => (q i x).mass (y i)

theorem pi_point [Finite ι] (a : ∀ i, α i) : (pi fun i => point (a i)) = point a := by
  cases nonempty_fintype ι
  apply mass_ext
  intro x
  simp [mass_point, prod_ite_zero, funext_iff]

theorem map_pi [Finite ι] (f : ∀ i, α i → β i) :
    ((pi p).map fun x i => f i (x i)) = pi fun i => (p i).map (f i) := by
  simpa only [map, pi_point] using bind_pi p (fun i x => point (f i x))

theorem pi_unif [Finite ι] [∀ i, Nonempty (α i)] :
    (pi fun i => unif (α i)) = unif (∀ i, α i) := by
  cases nonempty_fintype ι
  apply mass_ext
  intro x
  simp [Nat.card_pi, prod_inv_distrib]


/-- Product of deltas except at a coordinate. -/
theorem pi_single [Finite ι] [DecidableEq ι] (x : ∀ i, α i) (i : ι)
    (h : ∀ j, j ≠ i → p j = point (x j)) :
    pi p = (p i).map (Function.update x i) := by
  cases nonempty_fintype ι
  apply mass_ext
  intro y
  rw [mass_pi, ← mul_prod_erase _ _ (mem_univ i)]
  by_cases hy : ∀ j, j ≠ i → x j = y j
  · rw [prod_eq_one, mul_one]
    · have he : Function.update x i (y i) = y := by
        ext j
        by_cases hj : j = i
        · subst j; simp
        · simpa [hj] using hy _ hj
      rw [← mass_map_inj _ (Function.update_injective x i) (y i), he]
    · intro j hj
      rw [h _ (mem_erase.mp hj).1, mass_point, ite_eq_left (hy _ (mem_erase.mp hj).1)]
  · push Not at hy
    obtain ⟨j,hj,hne⟩ := hy
    rw [prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ _⟩), mul_zero, mass_map]
    · have hh (z) : Function.update x i z ≠ y := fun he =>
        hne (by simpa [hj] using congrFun he j)
      simp [event, hh]
    · rw [h _ hj, mass_point, ite_eq_right hne]


theorem update_pi [Finite ι] [DecidableEq ι] (i : ι) (q : Prob (α i)) :
    ((pi p).bind fun x => q.map (Function.update x i)) =
      pi (Function.update p i q) := by
  let r : ∀ j, α j → Prob (α j) :=
    Function.update (fun j => point) i (fun _ => q)
  have h (x : ∀ j, α j) : q.map (Function.update x i) = pi (fun j => r j (x j)) := by
    rw [pi_single _ x i]
    · simp [r]
    · intro j hj
      simp [r, hj]
  simp_rw [h]
  rw [bind_pi]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp only [r, Function.update_self]
    exact ext fun f => by rw [avg_bind, avg_const]
  · simp only [r, Function.update_of_ne hj]
    rfl

theorem resample_pi [Finite ι] [DecidableEq ι] (i : ι) :
    ((pi p).bind fun x => (p i).map (Function.update x i)) = pi p := by
  rw [update_pi, Function.update_eq_self]

theorem eval_pi [Finite ι] (i : ι) : (pi p).map (· i) = p i := by
  conv => lhs; arg 1; rw [← resample_pi p i]
  apply ext
  intro f
  simp [avg_bind]


theorem zip_pi [Finite ι] (q : ∀ i, Prob (β i)) :
    (((pi p).prod (pi q)).map fun z i => (z.1 i, z.2 i)) =
      pi (fun i => (p i).prod (q i)) := by
  change ((pi p).bind fun x => (pi q).map (fun y i => (x i,y i))) = _
  refine (bind_congr _ (fun x => map_pi q (fun i => Prod.mk (x i)))).trans ?_
  exact bind_pi p (fun i x => (q i).map (Prod.mk x))

end
end Prob
end OAI.NumberTheory.RankCircuits.Leaf
