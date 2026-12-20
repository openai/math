module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Pas
open Real

variable {X : Type*} [MetricSpace X]

/-- Moving rays with quadratic Frobenius recurrence. -/
structure Roll (o : X) (M : ℤ → ℝ → X → X) (θ C : ℝ) : Prop where
  /-- RMT only needs j≥0 (fills dummy M's arbitrarily at j<0). -/
  recu : ∀ j, 0 ≤ j → ∀ x, M j x o = M (j+1) (2 * cos θ * x) (M (j+2) (-x) o)
  iso : ∀ j x, Isometry (M j x)
  add : ∀ j x y, M j x (M j y o) = M j (x+y) o
  speed : ∀ j x, dist (M j x o) o ≤ C * |x|
  comm0 : ∀ j x y, Function.Commute (M 0 y) (M j x)
  comm1 : ∀ j x y, Function.Commute (M 1 y) (M j x)

namespace Roll
variable {o : X} {M : ℤ → ℝ → X → X} {θ C : ℝ}
variable (h : Roll o M θ C)

include h

lemma zero (j : ℤ) : M j 0 o = o :=
  (h.iso j 0).injective (by rw [h.add, add_zero])

lemma C_nn : 0 ≤ C := by
  simpa using dist_nonneg.trans (h.speed 0 1)

omit h in
/-- Render in the e₀,e₁ (not orthonormal!) coordinates. -/
def beam (o : X) (M : ℤ → ℝ → X → X) (a b : ℝ) := M 0 a (M 1 b o)

lemma beam_zero (a : ℝ) : beam o M a 0 = M 0 a o := by
  rw [beam, h.zero]

lemma zero_beam (b : ℝ) : beam o M 0 b = M 1 b o := by
  rw [beam, h.comm0, h.zero]

lemma beam_add (a b c d : ℝ) :
    M 0 a (M 1 b (beam o M c d)) = beam o M (a+c) (b+d) := by
  rw [beam, h.comm1 0, h.add, h.comm0 1 _ c, h.comm0 1, h.add, beam, h.comm1 0]

lemma act_beam {j : ℤ} {x a b : ℝ} (he : M j x o = beam o M a b) (c d : ℝ) :
    M j x (beam o M c d) = beam o M (c+a) (d+b) := by
  rw [beam, ← h.comm0, ← h.comm1 j, he, h.beam_add]

lemma beam_speed0 (a b : ℝ) : dist (beam o M a b) o ≤ C * (|a| + |b|) := by
  rw [add_comm, mul_add]
  apply (dist_triangle _ (M 0 a o) _).trans
  rw [beam, (h.iso _ _).dist_eq]
  exact add_le_add (h.speed _ _) (h.speed _ _)

lemma beam_dist (a b c d : ℝ) :
    dist (beam o M a b) (beam o M c d) = dist (beam o M (a-c) (b-d)) o := by
  rw [← (h.iso 1 (-d)).dist_eq, ← (h.iso 0 (-c)).dist_eq, h.beam_add, h.beam_add]
  rw [neg_add_cancel, neg_add_cancel, h.beam_zero, h.zero]
  rw [add_comm _ a, add_comm _ b]
  rfl

lemma beam_speed (a b c d : ℝ) :
    dist (beam o M a b) (beam o M c d) ≤ C * (|a-c| + |b-d|) := by
  rw [h.beam_dist]
  exact h.beam_speed0 ..

/-- Evaluate given any scalar-coordinate solution of the recurrence. -/
lemma solve (s : Set ℤ) (hs : s = Set.Ici 0 ∨ s = Set.univ)
    (hM : ∀ j ∈ s, ∀ x, M j x o = M (j+1) (2 * cos θ * x) (M (j+2) (-x) o))
    (a b : ℤ → ℝ)
    (h0 : a 0 = 1 ∧ b 0 = 0) (h1 : a 1 = 0 ∧ b 1 = 1)
    (ha : ∀ j, a j + a (j+2) = 2 * cos θ * a (j+1))
    (hb : ∀ j, b j + b (j+2) = 2 * cos θ * b (j+1))
    (j : ℤ) : j ∈ s → ∀ x, M j x o = beam o M (a j*x) (b j*x) := by
  let P (n : ℤ) := ∀ x, M n x o = beam o M (a n*x) (b n*x)
  have red {n} (hp : P (n+1)) (x : ℝ) :
      M (n+1) (2 * cos θ * x) (beam o M (a (n+2)*-x) (b (n+2)*-x)) =
      beam o M (a n*x) (b n*x) := by
    rw [h.act_beam (hp _)]
    congr 1
    · linear_combination -x * ha n
    · linear_combination -x * hb n
  intro hj
  suffices P j ∧ P (j+1) from this.1
  induction j using Int.induction_on with
  | zero =>
    norm_num
    constructor
    · intro x
      rw [h0.1, h0.2, zero_mul, one_mul, h.beam_zero]
    · intro x
      rw [h1.1, h1.2, zero_mul, one_mul, h.zero_beam]
  | succ n ih =>
    have hns : (n : ℤ) ∈ s := by rcases hs with rfl|rfl <;> simp
    obtain ⟨hp, hp'⟩ := ih hns
    refine ⟨hp', ?_⟩
    rw [add_assoc, one_add_one_eq_two]
    intro x
    obtain ⟨x, rfl⟩ : ∃ y, x = -y := ⟨-x, by simp⟩
    apply (h.iso (n+1) (2 * cos θ * x)).injective
    rw [red hp', ← hM n hns, hp]
  | pred n ih =>
    have hns : -(n:ℤ) ∈ s := by
      rcases hs with rfl|rfl
      · simp only [Set.mem_Ici] at hj ⊢
        omega
      · trivial
    obtain ⟨hp,hp'⟩ := ih hns
    have hbase : -(n:ℤ) - 1 + 1 = -n := by ring
    rw [← hbase] at hp hp'
    rw [add_assoc, one_add_one_eq_two] at hp'
    refine ⟨?_, hp⟩
    intro x
    rw [hM _ hj, hp', red hp]

omit h in
private lemma deg_sq (hθ : sin θ = 0) : cos θ ^ 2 = 1 := by
  simpa [hθ] using sin_sq_add_cos_sq θ

private lemma solve_deg (hθ : sin θ = 0)
    (s : Set ℤ) (hs : s = Set.Ici 0 ∨ s = Set.univ)
    (hM : ∀ j ∈ s, ∀ x, M j x o = M (j+1) (2 * cos θ * x) (M (j+2) (-x) o))
    {j : ℤ} (hj : j ∈ s) (x : ℝ) :
    M j x o = beam o M ((1-(j:ℝ)) * cos (j*θ) * x) (j * cos θ * cos (j*θ) * x) := by
  refine h.solve s hs hM (fun j => (1-(j:ℝ)) * cos (j*θ)) (fun j => j * cos θ * cos (j*θ))
    (by simp) ?_ ?_ ?_ j hj x
  · simpa [← sq] using deg_sq hθ
  · intro k
    push_cast
    rw [show (↑k + 2) * θ = (k*θ + θ) + θ by ring, show (↑k + 1) * θ = k*θ + θ by ring]
    simp only [cos_add, hθ]
    linear_combination ((k:ℝ)-1) * cos (k*θ) * deg_sq hθ
  · intro k
    push_cast
    rw [show (↑k + 2) * θ = (k*θ + θ) + θ by ring, show (↑k + 1) * θ = k*θ + θ by ring]
    simp only [cos_add, hθ]
    linear_combination -(k:ℝ) * cos θ * cos (k*θ) * deg_sq hθ

private lemma beam_skew (hθ : sin θ = 0) (t : ℝ) : beam o M (-t) (t*cos θ) = o := by
  by_contra hne
  let d := dist (beam o M (-t) (t*cos θ)) o
  have hd : 0 < d := dist_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (C * |t| / d)
  have hC := h.C_nn
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let k : ℤ := 2 * n
  let x := t / (2*n)
  have ck : cos (k*θ) = 1 := by
    clear hn hn0 x
    induction n with
    | zero => simp [k]
    | succ n ih =>
      dsimp [k]
      push_cast
      rw [show 2 * (↑n + 1) * θ = (2*n*θ + θ) + θ by ring]
      simp only [cos_add, hθ, mul_zero, sub_zero]
      rw [mul_assoc, ← sq, deg_sq hθ, mul_one]
      simpa [k] using ih
  have hx : (k:ℝ) * x = t := by
    dsimp [x, k]
    push_cast
    field_simp
  have e : M k x o = beam o M (-t+x) (t*cos θ) := by
    rw [h.solve_deg hθ _ (.inl rfl) h.recu (by change 0 ≤ k; unfold k; positivity), ck, ← hx]
    ring_nf
  have hd' : d ≤ C * |x| + C * |x| := by
    apply (dist_triangle _ (M k x o) _).trans
    refine add_le_add ?_ (h.speed ..)
    rw [e]
    simpa using h.beam_speed (-t) (t*cos θ) (-t+x) (t*cos θ)
  rw [div_lt_iff₀ hd] at hn
  rw [← hx, abs_mul, abs_of_pos (show (0:ℝ) < k by unfold k; push_cast; positivity)] at hn
  dsimp [k] at hn
  push_cast at hn
  apply lt_irrefl (0:ℝ)
  linear_combination hn + (n:ℝ) * hd'

omit h in
def vb (θ t : ℝ) := sin t / sin θ
omit h in
def va (θ t : ℝ) := cos t - cos θ * vb θ t

private lemma formula (s : Set ℤ) (hs : s = Set.Ici 0 ∨ s = Set.univ)
    (hM : ∀ j ∈ s, ∀ x, M j x o = M (j+1) (2 * cos θ * x) (M (j+2) (-x) o))
    (j : ℤ) (hj : j ∈ s) (x : ℝ) :
    M j x o = beam o M (va θ (j*θ)*x) (vb θ (j*θ)*x) := by
  by_cases hθ : sin θ = 0
  · rw [h.solve_deg hθ s hs hM hj]
    apply dist_eq_zero.mp
    rw [h.beam_dist]
    apply dist_eq_zero.mpr
    simp only [va, vb, hθ, div_zero]
    convert h.beam_skew hθ (j * cos (j*θ) * x) using 2 <;> ring
  have add {f : ℝ → ℝ} (h : ∀ t, f (t-θ) + f (t+θ) = 2 * cos θ * f t) (j : ℤ) :
      f (j*θ) + f (↑(j+2) * θ) = 2 * cos θ * f (↑(j+1)*θ) := by
    rw [← h]
    push_cast
    ring_nf
  refine h.solve s hs hM (fun j => va θ (j*θ)) (fun j => vb θ (j*θ))
    (by simp [va, vb]) (by simp [va, vb, hθ]) (add ?_) (add ?_) j hj x
  all_goals
    intro t
    simp [va, vb, sin_sub, sin_add, cos_sub, cos_add]
    ring

theorem formula_nn (j : ℤ) (hj : 0 ≤ j) (x : ℝ) :
    M j x o = beam o M (va θ (j*θ)*x) (vb θ (j*θ)*x) :=
  h.formula _ (.inl rfl) h.recu j hj x

theorem formula_all
    (hM : ∀ j x, M j x o = M (j+1) (2 * cos θ * x) (M (j+2) (-x) o))
    (j : ℤ) (x : ℝ) :
    M j x o = beam o M (va θ (j*θ)*x) (vb θ (j*θ)*x) :=
  h.formula _ (.inr rfl) (fun j _ => hM j) j trivial x

end Roll
end OAI.NumberTheory.RankCircuits.Pas
