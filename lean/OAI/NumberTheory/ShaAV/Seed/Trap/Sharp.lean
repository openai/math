module

public import OAI.NumberTheory.RankCircuits.Mist.Absolute

/-!
# Robust Bertini gives quantitative separation

Here we give the local estimate, free-standing. We have a system of sections on `X` endowed
with a distance and fiber norms, and assume it admits a cover by disks of radius `r` with
good Taylor estimates (in any direction) and bounded distortion. We axiomatize just the
needed properties of these disks — not keeping track of parametrizations — in
`TaylorCover`. Directions are represented directly by linear functionals giving derivative
in some local trivialization extending the frame at the center of the disk.

Suppose also we have a distinguished family within the unit ball of sections that separates
values quantitatively, at least locally. (This comes from a Segre map in our application.)
Let `h` be a tuple of unit ball sections with a robust Bertini property for perturbation by
the distinguished family: even after adding any two members with coefficients of norm
strictly less than one, there is no point and direction in which *both* value and derivative
of the tuple vanish.

We show (`TaylorCover.sharp`) that `h` is quantitatively transverse: in any direction at
least a value or derivative has a definite lower bound in norm. This persists under small
perturbations in the sup norm, still in our section space but not necessarily using just
the distinguished family. In particular any such perturbation has isolated zeros with a
uniform radius; in fact for two points close enough, their distance times an explicit
constant is a lower bound on the maximum of the two tuple norms.
-/

noncomputable section

@[expose] public section

namespace SAV.Trap

open OAI.NumberTheory.RankCircuits

variable {X K I J : Type*} [Field K] (v : AbsoluteValue K ℝ)
variable (W : X → ℝ) (S : Submodule K (X → K)) (d : X → X → ℝ)
  (test : X → Set ((X → K) →ₗ[K] K)) (r : ℝ)

/-- Along a direction at `x`, represented by a linear functional `L`, there is another
point `y` at distance comparable to `v t` with a Taylor estimate for any section in the unit
ball. -/
structure Step (x : X) (L : (X → K) →ₗ[K] K) (y : X) (t c : K) : Prop where
  lower : v t * r ≤ d x y
  upper : d x y * r ≤ v t
  weight : v c * W x = W y
  error : ∀ f ∈ S, (∀ x, v (f x) * W x ≤ 1) →
    v (c * f y - f x - t * L f) * W x ≤ (v t / r) ^ 2

/-- Disk cover with uniformly good Taylor estimates. -/
structure TaylorCover : Prop where
  pos : 0 < r
  small : r < 1
  weight_pos : ∀ x, 0 < W x
  first : ∀ x, ∀ L ∈ test x, ∀ f ∈ S, ∀ B, 0 < B → (∀ x, v (f x) * W x ≤ B) →
    v (L f) * W x ≤ B / r
  trial : ∀ x, ∀ L ∈ test x,
    ∃ y t c, 0 < v t ∧ v t < r ^ 4 ∧ Step v W S d r x L y t c
  cover : ∀ x y, 0 < d x y → d x y < r ^ 2 →
    ∃ L ∈ test x, ∃ t c, Step v W S d r x L y t c

/-- No test (think: directional derivative) simultaneously kills the whole tuple
at a point where also all values are zero. -/
def Clear (h : J → X → K) : Prop :=
  ∀ x, ∀ L ∈ test x, (∀ j, h j x = 0) → (∀ j, L (h j) = 0) → False

/-- Quantitative separation: near any point, there cannot be two approximate zeros with
precision finer than the distance scale times a fixed factor. -/
def Separates (h : J → X → K) : Prop :=
  ∀ x y, 0 < d x y → d x y ≤ r →
    ∃ j, r * d x y ≤ max (v (h j x) * W x) (v (h j y) * W y)

/-- Family separating nearby points well projectively. -/
structure Wide (g : I → X → K) : Prop where
  mem : ∀ i, g i ∈ S
  bound : ∀ i x, v (g i x) * W x ≤ 1
  wedge : ∀ x y, 0 < d x y → d x y < r →
    ∃ i j, r * d x y ≤ v (g i x * g j y - g j x * g i y) * W x * W y

/-- Bertini property, robust under perturbation by two members of the family. -/
def Robust (g : I → X → K) (h : J → X → K) : Prop :=
  ∀ i k (a b : J → K), (∀ j, v (a j) < 1) → (∀ j, v (b j) < 1) →
    Clear test (fun j => h j + a j • g i + b j • g k)

namespace TaylorCover

variable {v W S d test r} [Mist.Ultra v]
  (cov : TaylorCover v W S d test r)
  {g : I → X → K} (wide : Wide v W S d r g)
  {h : J → X → K} (robust : Robust v test g h)

include cov wide

private lemma minor (x : X) (L : (X → K) →ₗ[K] K) (hL : L ∈ test x) :
    ∃ i k, r ^ 2 ≤ v (g i x * L (g k) - g k x * L (g i)) * W x ^ 2 := by
  have hr := cov.pos
  have hs := cov.small
  have wx := cov.weight_pos x
  obtain ⟨y, t, c, ht, ht', step⟩ := cov.trial x L hL
  obtain ⟨i, k, hik⟩ := wide.wedge x y (by mist [step.lower]) (by mist [step.upper])
  let err u := c * g u y - g u x - t * L (g u)
  have err_bd (u m) : v (g m x * err u) * W x ^ 2 < v t * r ^ 2 := by
    have he : v (err u) * W x ≤ (v t / r) ^ 2 :=
      step.error _ (wide.mem u) (wide.bound u)
    mist only [he, wide.bound m x, wx, hr, ht, ht']
  refine ⟨i, k, ?_⟩
  have big : v t * r ^ 2 ≤ v (c * (g i x * g k y - g k x * g i y)) * W x ^ 2 := by
    rw [map_mul, sq (W x)]
    rw [← step.weight] at hik
    mist [step.lower]
  rw [show c * (g i x * g k y - g k x * g i y) =
    g i x * err k - g k x * err i + t * (g i x * L (g k) - g k x * L (g i)) by
      unfold err; ring] at big
  mist only [big, wx, ht, err_bd i k, err_bd k i]

include robust

/-- Quantitative transversality from robust Bertini. -/
lemma sharp (x : X) (L : (X → K) →ₗ[K] K) (hL : L ∈ test x) :
    ∃ j, r ^ 4 < max (v (h j x) * W x) (v (L (h j)) * W x) := by
  by_contra! he
  obtain ⟨i, k, hminor⟩ := cov.minor wide x L hL
  let D := g i x * L (g k) - g k x * L (g i)
  change r ^ 2 ≤ v D * W x ^ 2 at hminor
  have hr := cov.pos
  have hs := cov.small
  have wx := cov.weight_pos x
  have hD : D ≠ 0 := (v.pos_iff).mp (by mist)
  let c u j := (g u x * L (h j) - h j x * L (g u)) / D
  have small (u j) : v (c u j) < 1 := by
    unfold c
    mist [he j, wide.bound u x, cov.first x L hL _ (wide.mem u) 1 one_pos (wide.bound u)]
  apply robust i k (c k) (fun j => -c i j) (small k) (fun j => by mist only [small i j]) x L hL
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
    field_simp
    dsimp [D]
    ring
  · intro j
    simp only [map_add, map_smul, smul_eq_mul, c]
    field_simp
    dsimp [D]
    ring

/-- For all small perturbations (in unit sections), transversality and separation. -/
theorem perturb (hm : ∀ j, h j ∈ S) (hb : ∀ j x, v (h j x) * W x ≤ 1)
    (f : J → X → K) (fm : ∀ j, f j ∈ S)
    (near : ∀ j x, v (f j x - h j x) * W x ≤ r ^ 8) :
    Clear test f ∧ Separates v W d (r ^ 8) f := by
  have hr := cov.pos
  have hs := cov.small
  have fb (j x) : v (f j x) * W x ≤ 1 := by mist [hb j x, near j x, cov.weight_pos x]
  have good (x) (L) (hL : L ∈ test x) :
      ∃ j, r ^ 4 < max (v (f j x) * W x) (v (L (f j)) * W x) := by
    obtain ⟨j, hj⟩ := cov.sharp wide robust x L hL
    have hd := cov.first x L hL (f j - h j) (S.sub_mem (fm j) (hm j)) (r ^ 8)
      (pow_pos hr _) (near j)
    rw [map_sub] at hd
    exact ⟨j, by mist [near j x, cov.weight_pos x]⟩
  refine ⟨?_, ?_⟩
  · intro x L hL h0 h1
    obtain ⟨j, hj⟩ := good x L hL
    rw [h0, h1] at hj
    mist only [hr, hj]
  · intro x y hxy hsmall
    obtain ⟨L, hL, t, c, step⟩ := cov.cover x y hxy (by mist)
    obtain ⟨j, hj⟩ := good x L hL
    refine ⟨j, ?_⟩
    have he := step.error _ (fm j) (fb j)
    mist [cov.weight_pos x, step.upper, step.lower, step.weight]

end TaylorCover
end SAV.Trap
