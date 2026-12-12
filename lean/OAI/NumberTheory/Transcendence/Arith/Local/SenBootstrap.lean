module

public import OAI.NumberTheory.Transcendence.Arith.Local.SenWeights
import OAI.NumberTheory.Transcendence.Arith.Local.SenDrop

/-!
# Bootstrapping the cost

Given a filtration of open subgroups with steps controlled by additive
mod-`p` characters that lift through any short block, to characters
which are coboundaries in Cp (modulo the corresponding power of `p`), we
bootstrap the weight bounds to 1. Hence inertia in the first subgroup
belongs to all subsequent subgroups.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local.Sen

variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]

/-- A filtration in which mod-`p` characters admit lifts. Here `L` controls
the required length of the blocks in which lifts exist. -/
public structure Filtration (p : ℕ) [Fact p.Prime] (I : Type*) (L : ℕ) where
  G : ℕ → OpenSubgroup (GQp p)
  step : ∀ n, G (n+1) ≤ G n
  χ : ∀ n, I → G n → ZMod p
  ker : ∀ n (g : G n), (∀ i, χ n i g = 0) ↔ g.val ∈ G (n+1)
  lift : ∀ n i k, k ≤ L →
    ∃ ψ : G n → ZMod (p ^ (k+1)), AdditiveOn ψ ∧
      (∀ g, (ψ g).cast = χ n i g) ∧
      (∀ g : G n, g.val ∈ G (n+(k+1)) → ψ g = 0) ∧
      ∃ x : ℂ_[p], ∀ (g : G n) (z : ℤ), (z : ZMod (p ^ (k+1))) = ψ g →
        ‖g.val • x - x - z‖ ≤ ‖(p : ℂ_[p]) ^ (k+1)‖

namespace Filtration

variable {L : ℕ} (F : Filtration p I L)

private def Good (R : ℝ) := ∀ n i, Cost (F.χ n i) R

omit [Fintype I] in
private theorem mono {R S : ℝ} (h : F.Good R) (hle : R ≤ S) : F.Good S :=
  fun n i => (h n i).mono hle

omit [Fintype I] in
private theorem add (n i) : AdditiveOn (F.χ n i) := by
  obtain ⟨ψ, h, hr, _⟩ := F.lift n i 0 (Nat.zero_le _)
  change ∀ g, red p 0 (ψ g) = _ at hr
  intro g g'
  simp only [← hr, h g g', map_add]

/-- A block of length `k` costs at most `R ^ (q*k)` where `q` is
the number of coordinates and `R` bounds the cost per step. -/
private theorem block {R : ℝ} (h : F.Good R)
    {A : Type*} [AddCommGroup A] [Fintype A]
    (n k : ℕ) {ψ : F.G n → A} (hψ : AdditiveOn ψ)
    (hker : ∀ g : F.G n, g.val ∈ F.G (n+k) → ψ g = 0) :
    Cost ψ (R ^ (Fintype.card I * k)) := by
  classical
  induction k generalizing n with
  | zero =>
    rw [Nat.mul_zero, pow_zero]
    exact Cost.trivial (fun g => hker g g.prop)
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, mul_comm]
    have hχ : AdditiveOn (fun g i => F.χ n i g) :=
      fun g g' => funext fun i => F.add n i g g'
    refine Cost.descend hχ (Cost.pi (h n)) (F.step n)
      (fun g hg => (F.ker n g).mp (fun i => congrFun hg i)) hψ ?_
    rw [Nat.add_succ, ← Nat.succ_add] at hker
    exact ih _ (fun g g' => hψ ⟨_, F.step n g.prop⟩ ⟨_, F.step n g'.prop⟩)
      (fun g => hker ⟨_, F.step n g.prop⟩)

omit [Fintype I] in
private theorem start {R : ℝ} (hR : 1 < R) {k : ℕ} (hk : k ≤ L)
    (hp : ‖(p : Qpbar p)‖ ≤ R⁻¹)
    (hbig : R * axFactor p ^ 2 < R ^ (k+1)) :
    F.Good R := by
  intro n i
  obtain ⟨ψ, ha, hr, _, x, hx⟩ := F.lift n i k hk
  have hcost : Cost ψ (axFactor p) := cost_of_coboundary ha x (by simpa using hx)
  rw [show F.χ n i = fun g => red p k (ψ g) from (funext hr).symm]
  apply hcost.red_cost hR.le one_le_axFactor
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (wrap_linear hR.le p k hp) (by positivity))
  rw [← div_eq_mul_inv]
  exact (div_lt_one (by positivity)).mpr hbig

private theorem improve {R : ℝ} (hR : 1 < R) {k : ℕ} (hk : k ≤ L)
    (hp : ‖(p : Qpbar p)‖ ≤ (R ^ 2 ^ k)⁻¹)
    (hbig : 1 + 2 * (Fintype.card I * (k+1)) * 2 < 2 ^ k)
    (h : F.Good (R ^ 2)) : F.Good R := by
  intro n i
  obtain ⟨ψ, ha, hr, hker, _⟩ := F.lift n i k hk
  rw [show F.χ n i = fun g => red p k (ψ g) from (funext hr).symm]
  apply (F.block h n (k+1) ha hker).red_cost hR.le
    (one_le_pow₀ (one_le_pow₀ hR.le))
  apply lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (wrap_exponential hR.le p k hp) (by positivity))
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  simpa only [pow_add, pow_one, pow_mul] using pow_lt_pow_right₀ hR hbig

private theorem big (q : ℕ) : ∃ k, 1 + 2 * (q * (k+1)) * 2 < 2 ^ k := by
  let m := 12*q + 2
  refine ⟨m*2, ?_⟩
  rw [pow_mul]
  calc
    _ < m^2 := by dsimp [m]; nlinarith
    _ ≤ _ := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2

open Filter Topology in
private theorem small (k : ℕ) :
    ∃ R : ℝ, 1 < R ∧ ‖(p : Qpbar p)‖ ≤ (R ^ 2 ^ k)⁻¹ := by
  have h : ∀ᶠ R : ℝ in 𝓝 1, ‖(p : Qpbar p)‖ < (R ^ 2 ^ k)⁻¹ :=
    continuousAt_const.eventually_lt ((continuousAt_id.pow _).inv₀ (by simp))
      (by simpa using norm_p_lt_one p (Qpbar p))
  have h' : ∀ᶠ R : ℝ in 𝓝[>] 1, 1 < R := self_mem_nhdsWithin
  obtain ⟨R, hR, ht⟩ := (h'.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨R, hR, ht.le⟩

variable (p I)

private theorem bootstrap : ∃ L, ∀ F : Filtration p I L, ∀ R : ℝ, 1 < R → F.Good R := by
  obtain ⟨k, hk⟩ := big (Fintype.card I)
  obtain ⟨S, hS, ht⟩ := small (p := p) k
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (S * axFactor p ^ 2) hS
  refine ⟨max k l, fun F R hR => ?_⟩
  have init := F.start hS (le_max_right k l)
    (ht.trans (inv_anti₀ (by positivity) (le_self_pow₀ hS.le (by positivity))))
    (hl.trans_le (pow_le_pow_right₀ hS.le (Nat.le_succ _)))
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt S hR
  have hm' : S ≤ R ^ 2 ^ m := hm.le.trans (pow_le_pow_right₀ hR.le Nat.lt_two_pow_self.le)
  clear hm
  induction m generalizing R with
  | zero =>
    simpa using F.mono init hm'
  | succ m ih =>
    rcases le_total S R with h | h
    · exact F.mono init h
    rw [pow_succ', pow_mul] at hm'
    exact F.improve hR (le_max_left k l)
      (ht.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h _))) hk
      (ih _ (one_lt_pow₀ hR (by decide)) hm')


/-- Inertia in the initial open subgroup persists through the filtration,
if `L` is suitably chosen. -/
public theorem inertia_persists : ∃ L, ∀ F : Filtration p I L, ∀ g ∈ F.G 0,
    g ∈ inertia p → ∀ n, g ∈ F.G n := by
  obtain ⟨L, hL⟩ := bootstrap p I
  refine ⟨L, fun F g h0 hg n => ?_⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    apply (F.ker n ⟨g, ih⟩).mp
    intro i
    have h : Cost (F.χ n i) 1 := cost_one (F.step n)
      (fun _ h => (F.ker ..).mpr h i) (fun R hR => hL F R hR n i)
    exact h.eq_zero_of_inertia _ hg

end Filtration
end OAI.NumberTheory.Transcendence.Arith.Local.Sen
