module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Gravy
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Cold-credit estimates for homogeneous fluxes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet

open Filter Topology

variable {b : Buffet} {w ε G R ρ : ℝ}

def give (b : Buffet) := b.get - b.fee 1 / b.room 1

lemma give_eq (h : 0 < ρ) : b.get - b.fee ρ / b.room ρ = b.give := by
  rw [give, show b.room ρ = ρ*b.room 1 by rw [room,room]; ring,
    show b.fee ρ = ρ*b.fee 1 by rw [Good.fx,Good.fx]; ring,
    mul_div_mul_left _ _ h.ne']

lemma give_le (g : b.Good) : b.give ≤ b.get :=
  sub_le_self _ (div_pos (g.fee one_pos) (g.room_pos one_pos)).le

lemma tiny {I : Type} [Finite I] (b : Buffet) {d : ℝ} (h : 0 < d) (w : I → ℝ) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ i, b.room ρ * w i ≤ d := by
  rw [eventually_all]
  intro i
  have m : Tendsto (fun ρ => b.room ρ * w i) (𝓝[>] 0) (𝓝 0) := by
    simpa [room] using (((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
      |>.const_mul b.D).const_mul b.γ).mul_const (w i)
  exact m.eventually (ge_mem_nhds h)


structure FitsFlux (b : Buffet) (φ : ℝ → ℝ) : Prop where
  nn {x} : 0 < x → 0 ≤ φ x
  mono {x y} : 0 < x → x ≤ y → φ x ≤ φ y
  mul (x y) : φ (x*y) = x^b.n * φ y

lemma Funds.grant
    {φ : ℝ → ℝ} {M m : ℝ}
    (f : b.Funds G R w ε) (eq : M * φ b.c = R)
    (bill : m ∈ Set.Icc 0 M) (fits : b.FitsFlux φ) :
    m * φ b.get ≤ b.B ^ b.n * R ∧ m * (φ b.get - φ b.give) ≤ ε := by
  have k := f.shrinks one_pos
  have cost : m * φ b.get ≤ b.B ^ b.n * R := by
    refine (mul_le_mul_of_nonneg_right bill.2 (fits.nn f.get)).trans ?_
    rw [get,mul_comm b.c,fits.mul,mul_left_comm,eq]
  refine ⟨cost,?_⟩
  rw [mul_sub]
  refine f.reflux (mul_nonneg bill.1 (fits.nn f.get)) cost ?_ f.loss
  rw [mul_left_comm,← fits.mul]
  exact mul_le_mul_of_nonneg_left
    (fits.mono (mul_pos (by linarith only [f.tiny]) f.get) k) bill.1

lemma late (W C : ℝ) {j j' : ℝ} (hj : 0 < j) (hp : 0 < j') :
    ∃ q₀, ∀ {b : Buffet}, b.Good → b.c = C → q₀ ≤ b.q →
      W < b.W ∧ b.give < j*b.W ∧ b.get < j'*b.W := by
  use max W (max (C / j) (C / j')) + 1
  rintro b g rfl late

  replace late := (lt_add_one _).trans_le late
  rw [max_lt_iff,max_lt_iff,div_lt_iff₀' hj,div_lt_iff₀' hp] at late
  rw [Buffet.W, ← mul_assoc j,← mul_assoc j']
  exact ⟨late.1.trans_le (le_mul_of_one_le_right (zero_le_one.trans g.width)
      (by linarith only [g.largeB])),
    (give_le g).trans_lt (mul_lt_mul_of_pos_right late.2.1 g.B),
    mul_lt_mul_of_pos_right late.2.2 g.B⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet
