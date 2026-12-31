module

public import OAI.NumberTheory.Langlands.FinLaw.TV
public import OAI.NumberTheory.Langlands.FinLaw.Rational
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Universal rational approximation of finite laws

A sequence of rational-linear rationalizations of ℝ, fixing ℚ and converging pointwise.
Therefore preserves any finite system of rational affine equations exactly and inequalities
eventually. In particular approximates finite laws compatibly with supports, pushforwards
and conditioning on a *fixed rational* marginal.

Used for extension of channel states to real laws.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Snap

open FinLaw Filter Topology Module

private lemma exists_basis :
    ∃ (ι : Type) (b : Basis ι ℚ ℝ), (1 : ℝ) ∈ Set.range b := by
  have h : LinearIndepOn ℚ id {(1 : ℝ)} := .singleton one_ne_zero
  refine ⟨_, Basis.extend h, ?_⟩
  rw [Basis.range_extend]
  exact h.subset_extend _ rfl

private lemma dense (x : ℝ) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 x) ∧ (∀ n, QVal (f n)) ∧
      (x = 1 → ∀ n, f n = 1) := by
  by_cases h : x = 1
  · subst x
    exact ⟨_, tendsto_const_nhds, fun _ => .one, fun _ _ => rfl⟩
  obtain ⟨f, _, _, lim⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_mono x
  exact ⟨_, lim, fun _ => .cast _, fun h' => (h h').elim⟩

private lemma exists_snap :
    ∃ f : ℕ → ℝ →ₗ[ℚ] ℝ, (∀ n, f n 1 = 1) ∧ (∀ n x, QVal (f n x)) ∧
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 x)) := by
  obtain ⟨ι, b, i, hi⟩ := exists_basis
  choose g lim hq h1 using dense
  refine ⟨fun n => b.constr ℚ (fun j => g (b j) n), ?_, ?_, ?_⟩
  · intro n
    rw [← hi, Basis.constr_basis]
    exact (h1 _ hi n).trans hi.symm
  · intro n x
    rw [Basis.constr_apply]
    refine QVal.sum (fun j _ => ?_)
    simp only [Rat.smul_def]
    exact QVal.mul (.cast _) (hq _ n)
  · intro x
    simp only [Basis.constr_apply, Finsupp.sum]
    conv_rhs => rw [← b.linearCombination_repr x]
    exact tendsto_finsetSum _ fun _ _ => (lim _).const_smul _

public section

/-- Sequence of universal rational-linear rationalizations of ℝ. -/
def lin : ℕ → ℝ →ₗ[ℚ] ℝ := exists_snap.choose

lemma one (n) : lin n 1 = 1 := exists_snap.choose_spec.1 n

lemma rat (n x) : QVal (lin n x) := exists_snap.choose_spec.2.1 n x

lemma tendsto (x) : Tendsto (fun n => lin n x) atTop (𝓝 x) :=
  exists_snap.choose_spec.2.2 x

lemma mul (n) {x : ℝ} (hx : QVal x) (y : ℝ) :
    lin n (x * y) = x * lin n y := by
  obtain ⟨q, rfl⟩ := hx
  rw [← Rat.smul_def, map_smul, Rat.smul_def]

lemma fixed (n) {x : ℝ} (hx : QVal x) : lin n x = x := by
  simpa only [one, mul_one] using mul n hx 1

variable {α β : Type*}

private def Good (n : ℕ) (p : FinLaw α) : Prop :=
  ∀ x ∈ p.support, 0 < lin n (p x)

private lemma good (p : FinLaw α) : ∀ᶠ n in atTop, Good n p :=
  (p.support.eventually_all).mpr fun x hx => (tendsto (p x)).eventually_const_lt (p.pos hx)

private lemma mem {n : ℕ} {p : FinLaw α} (h : Good n p) (x) :
    x ∈ p.support ↔ 0 < lin n (p x) := by
  refine ⟨h x, fun hp => ?_⟩
  by_contra he
  rw [p.eq_zero he, map_zero] at hp
  exact hp.false

open scoped Classical in
/-- Rationalizations of a finite law, eventually by applying `lin` atomwise. -/
def law (n : ℕ) (p : FinLaw α) : FinLaw α :=
  if h : Good n p then {
    mass x := lin n (p x)
    support := p.support
    nonneg x := by
      by_cases hx : x ∈ p.support
      · exact (h x hx).le
      · rw [p.eq_zero hx, map_zero]
    sum_one := by rw [← map_sum, p.sum_one, one]
    mem_support := mem h _
  } else single p.nonempty.some

lemma law_rat (n) (p : FinLaw α) : (law n p).IsRat := by
  unfold law
  split
  · exact fun x => rat n (p x)
  · exact isRat_single _

lemma law_fixed (n) {p : FinLaw α} (h : p.IsRat) : law n p = p := by
  have hg : Good n p := fun x hx => by rw [fixed n (h x)]; exact p.pos hx
  rw [law, dite_eq_left hg]
  exact ext fun x => fixed n (h x)

lemma law_spec (p : FinLaw α) : ∀ᶠ n in atTop, ∀ x, law n p x = lin n (p x) := by
  filter_upwards [good p] with n hn
  rw [law, dite_eq_left hn]
  exact fun _ => rfl

lemma law_support (p : FinLaw α) : ∀ᶠ n in atTop, (law n p).support = p.support := by
  filter_upwards [good p] with n hn
  rw [law, dite_eq_left hn]

lemma law_tendsto (p : FinLaw α) : Tendsto (fun n => law n p) atTop (𝓝 p) :=
  FinLaw.tendsto_iff.mpr fun x => (tendsto _).congr' <| (law_spec p).mono fun _ h => (h x).symm

lemma law_prob (p : FinLaw α) : ∀ᶠ n in atTop, ∀ s, (law n p).prob s = lin n (p.prob s) := by
  classical
  filter_upwards [law_support p, law_spec p] with n hs hn s
  simp only [prob_eq_sum, hs, hn, map_sum]

lemma law_map (p : FinLaw α) (f : α → β) :
    ∀ᶠ n in atTop, (law n p).map f = law n (p.map f) := by
  filter_upwards [law_prob p, law_spec (p.map f)] with n hp hf
  ext y
  rw [map_apply, hp, hf, map_apply]

lemma bind_law {p : FinLaw α} (h : p.IsRat) (q : α → FinLaw β) :
    ∀ᶠ n in atTop, p.bind (fun x => law n (q x)) = law n (p.bind q) := by
  have all : ∀ᶠ n in atTop, ∀ x ∈ p.support, ∀ y, law n (q x) y = lin n (q x y) :=
    p.support.eventually_all.mpr fun _ _ => law_spec _
  filter_upwards [all, law_spec (p.bind q)] with n hq hb
  ext y
  rw [bind_apply, hb, bind_apply, expect_def, expect_def, map_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [hq x hx, mul n (h x)]

end

end OAI.NumberTheory.Langlands.Noise.Snap
