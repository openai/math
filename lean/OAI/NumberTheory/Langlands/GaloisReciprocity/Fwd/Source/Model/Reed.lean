module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model.Ring

/-!
# Raw rows and columns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter Real

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

open ArithmeticGeometry.Langlands

variable (m : Model ℓ)

open scoped _root_.Matrix
open Packet

def frame (M : ℕ) (b : Ori) (β : (m.F M).G) : Mat m.n (m.W M) :=
  match b with
  | .low => (m.label M β⁻¹)ᵀ
  | .high => m.label M β

lemma frame_mul (M : ℕ) (b : Ori) (β γ : (m.F M).G) :
    m.frame M b (β * γ) = m.frame M b β * m.frame M b γ := by
  cases b <;> simp [frame]

lemma frame_dot (M : ℕ) (β γ : (m.F M).G) :
    (fun i : m.Wire ↦ m.frame M .low β i.1 i.2) ⬝ᵥ
      (fun i ↦ m.frame M .high (β * γ) i.1 i.2) = (m.label M γ).trace := by
  simp only [frame, Matrix.transpose_apply, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc
    _ = (m.label M β⁻¹ * m.label M (β * γ)).trace := by
      simp [Matrix.trace, Matrix.mul_apply]
    _ = _ := by rw [← map_mul, inv_mul_cancel_left]

variable {m} {M : ℕ}

lemma Stamp.red {k l d e : ℕ} {x y : m.E} (hx : m.Stamp M k d x) (hy : m.Stamp M l e y) :
    m.red M (x * y) = m.red M x * m.red M y := by
  rw [Model.red, map_mul, Word.red_mul hx.local_int hy.local_int]; rfl

def Scale.raw (s : m.Scale) (M : ℕ) (b : Ori) (y : ℝ) (β : (m.F M).G) : m.Wire → m.W M :=
  m.red M (s.amp b y) • fun i ↦ m.frame M b β i.1 i.2

variable {p : Nat.Primes} {s : m.Scale} {ε : ℝ} (g : s.Good M ε)

namespace Scale.Good

include g

lemma repatch (b : Ori) {x y z : ℝ} (hx : ok M x) (hy : |y - x| ≤ 1) (hz : |z - x| ≤ 1) :
    ∃ c, m.Stamp M 4 1 c ∧ m.α c * s.fac b x y = s.fac b x z ∧
      ∀ β, s.raw M b z β = m.red M c • s.raw M b y β := by
  have h := g.cost b y (abs_le.mpr (by constructor <;> linarith [abs_le.mp hx, abs_le.mp hy]))
  have k := g.cost b z (abs_le.mpr (by constructor <;> linarith [abs_le.mp hx, abs_le.mp hz]))
  have l := k.1.times h.2
  refine ⟨_, l.cost (by decide), g.patch .., fun β ↦ ?_⟩
  rw [raw, raw, smul_smul, ← l.red h.1, mul_assoc, inv_mul_cancel₀ (g.nz b y), mul_one]

lemma pair {j r} (e : m.HasTrace p j r) (h : m.Stamp M 1 1 r) (hp : p ∈ m.s.good)
    {x y z} (hy : mesh M x y) (hz : mesh M (shift x p j) z) :
    ∃ c, m.Stamp M 4 1 c ∧
      m.α c = s.fac .low x y * s.fac .high (shift x p j) z * m.s.rho p j ∧
      ∀ β φ, IsConj (m.step M p) φ →
        s.raw M .low y β ⬝ᵥ s.raw M .high z (β * φ ^ j) = m.red M c := by
  have l := (g.paid .low hy).1
  have k := (g.paid .high hz).1
  refine ⟨_, ((l.times k).times h).cost (by decide), g.cross e .., fun β φ hc ↦ ?_⟩
  rw [(l.times k).red h, l.red k, raw, raw, smul_dotProduct, dotProduct_smul, m.frame_dot,
    smul_eq_mul, smul_eq_mul, e.label hp hc, mul_assoc]

end Scale.Good

variable {I : Type} [Fintype I] {b : Ori} {t : I → ℤ} {a : I → A} {d : ℕ}

lemma Echo.frame (e : m.Echo M p b t a d) (hp : p ∈ m.s.good)
    {φ} (hc : IsConj (m.step M p) φ) :
    ∑ i, m.red M (m.chip p b t a i) • m.frame M b (φ ^ t i) = 1 := by
  have h := e.label hp hc
  cases b with
  | low =>
    simpa [Model.frame, sign, Matrix.transpose_sum] using congrArg Matrix.transpose h
  | high =>
    simpa [Model.frame, sign] using h

include g in
lemma Scale.Good.relation (e : m.Echo M p b t a d) (hp : p ∈ m.s.good)
    {x y} {z : I → ℝ} (hy : mesh M x y) (hz : ∀ i, mesh M (shift x p (t i)) (z i)) :
    ∃ c : I → m.E,
      (∀ i, m.Stamp M 4 d (c i) ∧
        m.α (c i) * s.fac b (shift x p (t i)) (z i) = s.fac b x y * m.σ (a i)) ∧
      ∀ β φ, IsConj (m.step M p) φ →
        s.raw M b y β = ∑ i, m.red M (c i) • s.raw M b (z i) (β * φ ^ t i) := by
  have l := (g.paid b hy).1
  have k (i) := g.paid b (hz i)
  let c (i) := s.amp b y * (s.amp b (z i))⁻¹ * m.chip p b t a i
  have stamp (i) : m.Stamp M 4 d (c i) := (l.times (k i).2).times (e.cost i)
  refine ⟨c, fun i ↦ ⟨stamp i, g.tilt b p _ _ _ _ (e.rent i)⟩, fun β φ hc ↦ ?_⟩
  have eq (i) : m.red M (c i) * m.red M (s.amp b (z i)) =
      m.red M (s.amp b y) * m.red M (m.chip p b t a i) := by
    rw [← (stamp i).red (k i).1]
    unfold c
    rw [mul_right_comm, mul_assoc (s.amp b y), inv_mul_cancel₀ (g.nz _ _), mul_one]
    exact l.red (e.cost i)
  simp only [raw, smul_smul, eq]
  simp only [← smul_smul, ← Finset.smul_sum]
  congr 1
  have mat : ∑ i, m.red M (m.chip p b t a i) • m.frame M b (β * φ ^ t i) = m.frame M b β := by
    simp_rw [frame_mul, ← mul_smul_comm, ← Finset.mul_sum, e.frame hp hc, mul_one]
  rw [← mat]
  ext
  simp [Matrix.sum_apply]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
