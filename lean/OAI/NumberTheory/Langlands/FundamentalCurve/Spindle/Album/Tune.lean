module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album.Performance

/-!
# Tuning bills for plane fees

Transferring sector and grade fees through a joint performance.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album

open scoped Ac Matrix.Norms.Elementwise
open Var Mirror Entangle Matrix

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} [Measured C] [LengthComplete C]
variable {σ ι : Type} [Fintype σ] [Fintype ι] {X : σ → C}

omit [Fintype ι] in
lemma exists_diag_probe (f : Test ι →ₗ[ℝ] ℝ) (B : Matrix ι (Fin 2) ℝ) (a) :
    ∃ t, ∀ x : Plane, diag t x = f (probe a (B *ᵥ x)) := by
  let y (j) (i) := B i j
  let g := f (mix a (y 0) (y 1))
  refine ⟨![f (probe a (y 0)) - g, f (probe a (y 1)) - g, g], fun x => ?_⟩
  rw [show B *ᵥ x = x 0 • y 0 + x 1 • y 1 by
        ext i; simp [mulVec, dotProduct, y, Fin.sum_univ_two, mul_comm],
      probe_add]
  simp [diag, form, g]; ring

lemma exists_diag_shift (q : ι → ℝ) (p : Matrix ι (Fin 2) ℝ) :
    ∃ t, ∀ x : Plane, diag t x = ∑ i, q i * (p *ᵥ x) i ^ 2 := by
  let f : Test ι →ₗ[ℝ] ℝ := {
    toFun := fun w => ∑ i, q i * w 0 i i
    map_add' := by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by simp [Finset.mul_sum, mul_left_comm]
  }
  simpa [f, probe, vecMulVec, sq] using exists_diag_probe f p 0


structure Tuned {α : Type} [Fintype α]
    (slot : α → ι) (q : α → ℝ) (A : Matrix ι (Fin 2) ℝ)
    (p : Matrix α (Fin 2) ℝ) (t : Triple) : Prop where
  mul x : (A *ᵥ x) ∘ slot = p *ᵥ x
  diag x : diag t x = ∑ i, q i * (p *ᵥ x) i ^ 2

section
variable {α : Type} [Fintype α]
omit [Fintype ι]

lemma exists_tuned (slot : α → ι) (q) (A) : ∃ p t, Tuned slot q A p t := by
  obtain ⟨t, ht⟩ := exists_diag_shift q (A.submatrix slot id)
  exact ⟨_, t, fun _ => rfl, ht⟩

lemma Tuned.bill {slot : α → ι} {q A p t} (h : Tuned slot q A p t)
    (x : Plane) (g : M.Sq α) (r : ℝ) :
    AlignCal.bill M q g r ((A *ᵥ x) ∘ slot) =
      M.eval g (slotSq M p x) + Spindle.diag t x * r := by
  rw [AlignCal.bill, h.mul, h.diag]
  rfl

end

variable {b : Album S} {P : Placard X ι}
    {s : Sheet S (bipro X)} {e : s.ι ≃ σ}
    {slot : s.slot → ι} {q : s.slot → ℝ}
    (h : b.Plays P s e slot q)
    {A p t} (k : Tuned slot q A p t)

include h k

lemma Plays.slope (i x) :
    P.slope (e i) (probe 0 (A *ᵥ x)) = fee p t (s.mean i) x := by
  rw [h.sector, k.bill, mul_one, fee]

lemma Plays.mixSlope (i x y) :
    P.slope (e i) (mix 0 (A *ᵥ x) (A *ᵥ y)) =
      (fee p t (s.mean i) (x+y) - fee p t (s.mean i) x - fee p t (s.mean i) y) / 2 := by
  rw [← h.slope k, mulVec_add, probe_add, map_add, map_add, map_smul, smul_eq_mul,
    h.slope k, h.slope k]
  ring

variable {n} {F : FlagChain (Sb (bipro X)) n} (hg : P.chart.Good F)
include hg

lemma Plays.energyEq (x) :
    P.chart.gW F (probe 0 (A *ᵥ x)) =
      F.chainFuel s.reg (fun u =>
        (Sleeve.mk s n F).d (slotSq M p x) u + diag t x * rk u) := by
  rw [h.energy F hg]
  simp_rw [k.bill]; rfl

lemma Plays.theta (i) (hi : F.mass i ≠ 0) (x) :
    P.chart.θ F i (probe 0 (A *ᵥ x)) =
      fee p t ((Sleeve.mk s n F).slope i) x := by
  change (F.mass i)⁻¹ * (P.chart.d _ (F.hi i) - P.chart.d _ (F.lo i)) = _
  rw [h.price (U := F.hi i) (hg.reg _) ((h.sleeve F hg).regular _), k.bill,
      h.price (U := F.lo i) (hg.reg _) ((h.sleeve F hg).regular _), k.bill]
  rw [fee, Sleeve.slope]
  simp [ModeAlg.eval, smul_mul_assoc, sub_mul]
  have hz : (F.mass i)⁻¹ * (rk (F.hi i) - rk (F.lo i)) = 1 :=
    inv_mul_cancel₀ hi
  linear_combination diag t x * hz

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album
