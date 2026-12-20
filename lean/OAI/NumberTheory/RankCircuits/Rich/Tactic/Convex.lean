module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Base
public import OAI.NumberTheory.EllipticRank.Oracle.Maximize
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

variable {G : Scale} {I J : Obj} {f : I → G.R}

/-- Maximizing out an extra internal variable preserves reward.
Constant-domain convenience form of `Reward.of_max`. -/
theorem Reward.of_max_pair (h : I → J → G.R)
    (ub : ∀ i j, h i j ≤ f i)
    (eq : ∀ i, ∃ j, h i j = f i)
    (reward : Reward (fun z : I ×ᵢ J => h (ifst z) (isnd z)) := by rich) :
    Reward f := by
  refine reward.of_max (fun i z => ifst z = i) (by rintro _ _ rfl; exact ub ..) ?_
  intro i
  obtain ⟨j,e⟩ := eq i
  exact ⟨ipair i j,by simp,by simpa⟩

theorem Reward.bdd_above (hf : Reward f) : ∃ b, ∀ i, f i ≤ b := by
  cases isEmpty_or_nonempty I
  · exact ⟨0,isEmptyElim⟩
  obtain ⟨i,h⟩ := hf.exists_max
  exact ⟨_,h⟩

/-- Compose with a function admitting nonnegative subgradients on
a bounding interval; require legality of values and slopes along
the probe mesh. -/
theorem Reward.of_tangent (hf : Reward f)
    (g s : G.R → G.R)
    (a b : G.R) (ab : a ≤ b) (bound : ∀ i, f i ∈ Set.Icc a b)
    (nn : ∀ x ∈ Set.Icc a b, 0 ≤ s x)
    (tan : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, g x + s x * (y - x) ≤ g y)
    (lg : Legal (fun j => g (Scale.probeMesh a b j)) := by rich)
    (ls : Legal (fun j => s (Scale.probeMesh a b j)) := by rich) :
    Reward (fun i => g (f i)) := by
  let t := Scale.probeMesh a b
  have ht j : t j ∈ Set.Icc a b := Scale.probeMesh_bounds ab j
  have tg : Global t := by rich
  have gg : Global (fun j => g (t j)) := lg.global
  have sg : Global (fun j => s (t j)) := ls.global
  have sn j := nn (t j) (ht j)
  refine of_max_pair (fun i j => g (t j) + s (t j) * (f i - t j))
    (fun i j => tan _ (ht j) _ (bound i)) ?_
  intro i
  obtain ⟨j,hj⟩ := Scale.probeMesh_surject (bound i).1 (bound i).2
  exact ⟨j,by simp [t,hj]⟩

private theorem pow_tangent {x y : G.R} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x ^ (n+1) + (n+1 : G.R) * x^n * (y-x) ≤ y ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc
      _ ≤ (x ^ (n+1) + (n+1 : G.R) * x^n * (y-x)) * y := by
        have p : 0 ≤ (n+1 : G.R) * x^n * (y-x)^2 := by rich
        apply sub_nonneg.mp
        convert p using 1
        ring
      _ ≤ y ^ (n+1+1) := by
        rw [pow_succ y (n+1)]
        exact mul_le_mul_of_nonneg_right ih hy

/-- On nonnegative inputs, powering preserves rewards: tangent envelope. -/
@[rich] theorem Reward.pow (nn : ∀ i, 0 ≤ f i) (hf : Reward f) (n : ℕ) :
    Reward (fun i => f i ^ n) := by
  cases n with
  | zero => simp only [pow_zero]; rich
  | succ n =>
    obtain ⟨b,h⟩ := hf.bdd_above
    exact hf.of_tangent (fun x => x ^ (n+1)) (fun x => (n+1 : G.R) * x ^ n)
      0 (b ⊔ 0) (le_max_right ..) (fun i => ⟨nn i,le_max_of_le_left (h i)⟩)
      (fun _ hx => by rich [hx.1])
      (fun _ hx _ hy => pow_tangent hx.1 hy.1 n)

@[rich 980] theorem TwoWay.reward_pow {n : ℕ} (hn : Even n) (hf : TwoWay f) :
    Reward (fun i => f i ^ n) :=
  (hf.reward_abs.pow (fun _ => abs_nonneg _) n).congr fun _ => hn.pow_abs _

attribute [rich_side] even_two even_two_mul Even.add
