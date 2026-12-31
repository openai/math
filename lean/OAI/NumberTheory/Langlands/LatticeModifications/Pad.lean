module

public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff

/-!
# Uniform depth clearance
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Metric
open scoped Classical

namespace ClockData

variable {Leg : Type} {c : ClockData Leg} {p : ℝ} {prec : Leg → Leg → Prop}

lemma drop_of_dip [DecidableEq c.Osc] (hp : 2 ≤ p) {a : ℝ} (ha : 0 ≤ a) {z : c.Osc → ℝ}
    (h : ∀ i, (fun j => z j - if j = i then a else 0) ∈ c.dropCone p prec) :
    c.Drop p prec a z where
  pos i := by simpa using (mem_dropCone.mp (h i)).pos i
  leg {i j} hi k l := by
    let r : c.Osc := ⟨.inl i, k⟩
    let s : c.Osc := ⟨.inl j, l⟩
    have hh := (mem_dropCone.mp (h r)).leg hi k l
    change 0 < z r - (if r = r then a else 0) - (z s - (if s = r then a else 0)) at hh
    change a < z r - z s
    by_cases e : s = r
    · simp [e] at hh
    simp [e] at hh
    linarith
  cut i j k l := by
    let r : c.Osc := ⟨.inl i, k⟩
    let s : c.Osc := ⟨.inl j, l⟩
    have hh := (mem_dropCone.mp (h r)).cut i j k l
    change 0 < p * (z r - (if r = r then a else 0)) - (z s - (if s = r then a else 0)) at hh

    change a < p * z r - z s
    rw [ite_eq_left rfl] at hh
    split at hh <;> linarith [mul_le_mul_of_nonneg_right hp ha]

end ClockData
namespace Stand

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}
  {v : I → Venue l y} {Z : Finset ℕ} {B : Stand v Z}

lemma pad {z : S.Pegboard Z → ℝ} {g : ℝ} (hg : 0 ≤ g)
    (h : closedBall z (10*g) ⊆ B.cone) (k : Z) :
    (y k).Clear (B.atSlot k).reading p (8*g) (fun i => z (k,i) - g) := by
  apply ClockData.drop_of_dip (by exact_mod_cast p.property.two_le) (by positivity)
  intro i
  let y' := fun a : S.Pegboard Z => z a - g - if a.2 = i then 8*g else 0
  have hm : y' ∈ closedBall z (10*g) := by
    rw [mem_closedBall, dist_pi_le_iff (by positivity)]
    intro a
    rw [Real.dist_eq, abs_le]
    dsimp [y']
    split <;> constructor <;> linarith
  exact h hm k

lemma pad_base {U : UFrame I} {v0 : Venue l y}
    (hb : B.Good U v0.tariff)
    {z : S.Pegboard Z → ℝ} {g u : ℝ} (hg : 0 ≤ g) (hu : 0 < u)
    (h : closedBall z (10*g) ⊆ B.cone) (k : Z) :
    (y k).Clear (B.atSlot k).reading p (v0.tariff k + u * (8*g))
      ((B.atSlot k).base + u • fun i => z (k,i) - g) := by
  have hd := (pad hg h k).smul hu
  rcases (hb k).setBack with ⟨ho,e⟩ | hclear

  · rw [Venue.tariff, (v0.quake k).tariff_of_ordinary ho, e, zero_add, zero_add]
    exact hd
  exact hclear.add hd

end Stand
end OAI.NumberTheory.Langlands.LatticeModifications
