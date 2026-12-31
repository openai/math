module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Small

/-!
# Cyclic recurrences

For a monic polynomial μ, record the coordinates of the powers
modulo μ. If the finitely many entries in the transition matrix
come from E, all entries in the sequence cost at most linear
house budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open Polynomial NumberField Word Real

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

section
variable {k : Type} [Field k] (μ : k[X])

def tailCoeff (n : ℕ) (i : Fin μ.natDegree) : k :=
  (X ^ n %ₘ μ).coeff i

variable {μ} (hμ : μ.Monic)
include hμ

lemma sum_tailCoeff (n : ℕ) :
    X ^ n %ₘ μ = ∑ i : Fin μ.natDegree, tailCoeff μ n i • X ^ (i : ℕ) := by
  symm
  simpa only [tailCoeff, smul_eq_C_mul, ← C_mul_X_pow_eq_monomial] using
    (sum_modByMonic_coeff (p := X ^ n) hμ degree_le_natDegree)

lemma tailCoeff_step (n : ℕ) (i : Fin μ.natDegree) :
    tailCoeff μ (n+1) i =
      ∑ j : Fin μ.natDegree, tailCoeff μ n j * tailCoeff μ (j.val+1) i := by
  rw [tailCoeff, pow_succ]
  have a : (X ^ n * X) %ₘ μ = ((X ^ n %ₘ μ) * X) %ₘ μ := by
    rw [mul_modByMonic, mul_modByMonic (_ %ₘ _) X,
      (modByMonic_eq_self_iff hμ).mpr (degree_modByMonic_lt _ hμ)]
  rw [a, sum_tailCoeff hμ, Finset.sum_mul]
  change (modByMonicHom μ (∑ _ : _, _)).coeff _ = _
  rw [map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_mul_assoc, map_smul, coeff_smul, smul_eq_mul, ← pow_succ]
  rfl

end

variable {I : Type} (c : Codec E K)

/-- Simultaneous house budget. -/
private def Box (x : I → K) (B : ℝ) : Prop :=
  ∃ (d : 𝓞 E) (e : I → 𝓞 E), d ≠ 0 ∧ house (d : E) ≤ B ∧
    (∀ i, house (e i : E) ≤ B) ∧ (∀ i, x i * c.emb d = c.emb (e i))

variable {c} {x : I → K} {B : ℝ}

private lemma Box.mono (h : Box c x B) {D} (le : B ≤ D) : Box c x D := by
  obtain ⟨d, e, hd, bd, be, eq⟩ := h
  exact ⟨d, e, hd, bd.trans le, fun i => (be i).trans le, eq⟩

private lemma Box.pair (h : Box c x (exp B)) (i : I) :
    ∃ p : Pair E B B, c.emb p.value = x i := by
  obtain ⟨d, e, hd, bd, be, eq⟩ := h
  let p : Pair E B B := ⟨e i, d, hd, bd, be i⟩
  refine ⟨p, mul_right_cancel₀ ((_root_.map_ne_zero c.emb).mpr p.den_ne) ?_⟩
  rw [← map_mul, p.mul_den]
  exact (eq i).symm

variable [Fintype I]

private lemma exists_box (h : ∀ i, ∃ z, c.emb z = x i) : ∃ B, Box c x B := by
  choose z hz using h
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 E)) z
  choose e he using hd
  obtain ⟨B, hB⟩ := Finite.exists_le (fun i => house (e i : E))
  refine ⟨max (house (d.val : E)) B, d, e, nonZeroDivisors.coe_ne_zero d, le_max_left ..,
    fun i => (hB i).trans (le_max_right ..), fun i => ?_⟩
  rw [← hz, mul_comm, ← map_mul]
  exact congrArg c.emb ((Algebra.smul_def ..).symm.trans (he i).symm)

private lemma Box.step {y : I × I → K} (hx : Box c x B) {D} (hy : Box c y D) :
    Box c (fun i => ∑ j, x j * y (j, i)) (B * (D * (1 + Fintype.card I))) := by
  obtain ⟨a, f, ha, ba, bf, xf⟩ := hx
  obtain ⟨b, g, hb, bb, bg, yg⟩ := hy
  have b₁ := (house_nonneg _).trans ba
  have b₂ := (house_nonneg _).trans bb
  rw [← mul_assoc]
  refine ⟨a*b, fun i => ∑ j, f j * g (j, i), mul_ne_zero ha hb, ?_, ?_, ?_⟩
  · push_cast
    exact (house_mul_le ..).trans ((mul_le_mul ba bb (house_nonneg _) b₁).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))))
  · intro i
    push_cast
    unfold house
    rw [map_sum]
    apply (norm_sum_le_of_le _ fun j _ =>
      (house_mul_le ..).trans (mul_le_mul (bf j) (bg _) (house_nonneg _) b₁)).trans
    simp; nlinarith
  · intro i
    push_cast
    simp only [Finset.sum_mul, map_mul, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← xf, ← yg]
    ring

private lemma box_orbit {x : ℕ → I → K} {y : I × I → K}
    (init : ∀ i, ∃ z, c.emb z = x 0 i)
    (tran : ∀ p, ∃ z, c.emb z = y p)
    (step : ∀ n i, x (n+1) i = ∑ j, x n j * y (j, i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, Box c (x n) (exp (C * (n+1))) := by
  obtain ⟨B, b⟩ := exists_box init
  obtain ⟨D, d⟩ := exists_box tran
  let C := max 1 (max B (D * (1 + Fintype.card I)))
  have le := (add_one_le_exp C).trans' (add_le_add_left (le_max_right ..) _)
  have eq : max B (D * (1 + Fintype.card I)) ≤ exp C :=
    le.trans' (by linarith)
  refine ⟨C, le_max_left .., fun n => ?_⟩
  induction n with
  | zero =>
    simpa using b.mono ((le_max_left ..).trans eq)
  | succ n ih =>
    rw [funext (step n), Nat.cast_succ, mul_add C (_+1), mul_one, exp_add]
    exact (ih.step d).mono (mul_le_mul_of_nonneg_left ((le_max_right ..).trans eq) (by positivity))

/-- A linear budget for exact expressions in E. -/
def TailBudget (c : Codec E K) (μ : K[X]) (C : ℝ) : Prop :=
  ∀ (k : ℕ) i, ∃ p : Pair E (C*(k+1)) (C*(k+1)), c.emb p.value = tailCoeff μ k i

variable {μ : K[X]}

theorem exists_tailBudget (hμ : μ.Monic)
    (alg : ∀ k ≤ μ.natDegree, ∀ i, ∃ z, c.emb z = tailCoeff μ k i) :
    ∃ C : ℝ, 1 ≤ C ∧ TailBudget c μ C := by
  obtain ⟨C, hC, orb⟩ := box_orbit (y := fun p => tailCoeff μ (p.1.val+1) p.2)
    (alg 0 (Nat.zero_le _)) (fun p => alg _ p.1.isLt p.2) (tailCoeff_step hμ)
  exact ⟨C, hC, fun k => (orb k).pair⟩

/-- Late collision sharpens to an exact expression at no extra cost. -/
theorem TailBudget.tighten {C} (h : TailBudget c μ C) {k i n} {d e : ℝ}
    (norm : ‖tailCoeff μ k i‖ ≤ 1)
    (hcol : Collision c (red n (tailCoeff μ k i)) d e)
    (hs : 1 + (C*(k+1) + max d e) ≤ n * log c.base) :
    ∃ p : Pair E d e, c.emb p.value = tailCoeff μ k i := by
  obtain ⟨p, hp⟩ := h k i
  obtain ⟨q, hq⟩ := hcol.exists_pair
  refine ⟨q, ?_⟩
  rw [hq.unique (p.fits_of_exact (by rw [hp]; exact red_self norm)), hp]
  apply le_trans _ hs
  rw [add_comm e, max_comm, ← add_max]

/-- A double collision pattern: small fixed shifts at every large depth
and arbitrarily late shifts at sufficient depth. Late denominator rate
zero; also allows any set of upper bounds for the archimedean rate. -/
structure Double (c : Codec E K) (μ : K[X]) (S : Set ℝ) : Prop where
  monic : μ.Monic
  norm (k i) : ‖tailCoeff μ k i‖ ≤ 1
  early (k) : k ≤ μ.natDegree → ∀ i, ∀ᶠ n : ℕ in Filter.atTop,
    Collision c (red (n+n) (tailCoeff μ k i)) (n * log c.base / 2) (n * log c.base / 2)
  late (C : ℝ) (hC : 1 ≤ C) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ (k n : ℕ) (d e : ℝ),
      N ≤ k ∧ 1 + (C*(k+1) + max d e) ≤ n * log c.base ∧
      d ≤ ε*k ∧ (∀ s ∈ S, e ≤ (s+ε)*k) ∧
      ∀ i, Collision c (red n (tailCoeff μ k i)) d e

variable {L : Type} [Field L]

/-- The resulting small recurrence relations. -/
def Relations (ι : E →+* L) (x : L) (m : ℕ) (S : Set ℝ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (N : ℕ),
    ∃ (k : ℕ) (d e : ℝ) (f : Fin m → Pair E d e),
      N ≤ k ∧ d ≤ ε*k ∧ (∀ s ∈ S, e ≤ (s+ε)*k) ∧
      x^k = ∑ i, ι (f i).value * x^(i.val)

lemma Double.relations {S} (h : Double c μ S) (j : K →+* L) {z : L}
    (hz : (μ.map j).IsRoot z) :
    Relations (j.comp c.emb) z μ.natDegree S := by
  obtain ⟨C, hC, tail⟩ := exists_tailBudget h.monic fun k hk i =>
    mem_range_of_collisions (h.norm ..) (h.early k hk i)
  intro ε hε N
  obtain ⟨k, n, d, e, hN, hs, hd, he, col⟩ := h.late C hC ε hε N
  choose f hf using fun i => tail.tighten (h.norm ..) (col i) hs
  refine ⟨k, d, e, f, hN, hd, he, ?_⟩
  have rt : eval₂RingHom j z μ = 0 := by
    change eval₂ j z μ = 0
    rwa [← eval_map]
  have eq := congrArg (eval₂RingHom j z) (modByMonic_add_div (X^k) μ)
  rw [map_add, map_mul, rt, zero_mul, add_zero, sum_tailCoeff h.monic, map_sum] at eq
  simpa [smul_eq_C_mul, hf] using eq.symm

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
