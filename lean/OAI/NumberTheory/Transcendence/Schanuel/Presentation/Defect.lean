module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.RowBlocks
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Complement
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sector

/-!
# Algebra of interchange
-/

@[expose] public noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (b : VolumeData)

variable (p : PP X) (q : PP Y)

lemma defect_formula :
    defect b p q =
      Fintype.card q.K * p.gen.total b + Fintype.card p.K * q.gen.total b -
      (p.prod q).cond.total b +
      Fintype.card Y * p.cond.total b + Fintype.card X * q.cond.total b := by
  have e : (p.prod q).gen.total b = (p.gen.prod q.gen).total b :=
    Gen.total_reindex _ _ (PP.zip ..)
  rw [defect,net,e,Gen.total_prod,net,net]
  simp only [Fintype.card_sum,Nat.cast_add]
  ring

lemma photo_gen_total :
    (photo p.gen q.gen).gen.total b = (p.prod q).cond.total b := by
  rw [gen_photo,Gen.total_reindex]

lemma defect_views :
    defect b p q = (negative p.gen q.gen).total b - (photo p.gen q.gen).total b := by
  have e : (negative p.gen q.gen).gen.total b = (p.cond.prod q.gen).total b :=
    Gen.total_reindex _ _ (Equiv.prodSumDistrib ..).symm
  rw [defect_formula,PP.total,PP.total,e,photo_gen_total,cond_photo,cond_negative,
    show front p.gen = p.cond from rfl, show front q.gen = q.cond from rfl,
    Gen.total_prod,Gen.total_prod,Gen.total_prod]
  simp only [Fintype.card_sum,Nat.cast_add]
  ring

/-- When there is nothing to condition in p both views have no output. -/
lemma defect_zero [Totals] [IsEmpty p.K] : defect b p q = 0 := by
  rw [defect_views,Totals.empty,Totals.empty,sub_self]

lemma cond_swap : (p.prod q).cond.total b = (q.prod p).cond.total b := by
  let f : ((p.K ⊕ X) × q.K ⊕ p.K × Y) ≃ (q.prod p).K :=
    Equiv.sumCongr (Equiv.prodComm ..) (Equiv.prodComm ..)
  rw [← photo_gen_total, ← Gen.total_reindex (q.prod p).cond b f]
  symm
  apply Gen.Injection.total
  refine ⟨Equiv.prodComm ..,fun _ _ _ r => ⟨r.2,r.1⟩,(Equiv.prodComm ..).injective,?_,
    fun _ i h => (h ((Equiv.prodComm ..).surjective i)).elim⟩
  rintro (⟨_,_⟩|⟨_,_⟩) i <;> exact mul_comm ..

lemma defect_symm : defect b p q = defect b q p := by
  rw [defect_formula,defect_formula,cond_swap]
  ring

/-- The conjugate output resource. -/
abbrev foil := Cross.trail p.gen.shadow

lemma foil_prod : foil (p.prod q) = (foil p).prod (foil q) := by
  change Cross.trail (((p.gen.prod q.gen).shadow).rows _ (PP.zip ..).injective) = _
  rw [Gen.shadow_prod]
  rfl

lemma foil_near {a M : ℝ} (t : p.gen.Thread a) (hM : a + p.portLayout.rad + b.t ≤ M) :
    |net b p + (foil p).total b.flip| ≤ p.size * (8 * M) := by
  calc
    _ = |p.gen.total b - (p.cond.total b - (foil p).total b.flip)| := by unfold net; ring_nf
    _ ≤ _ := by
      apply (abs_sub ..).trans
      apply (add_le_add (t.total_near b) (t.complements b)).trans
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ p.size_nonneg
      linarith

lemma tight_estimate {s t M : ℝ} (tp : p.gen.Thread s) (tq : q.gen.Thread t)
    (hh : b.t + p.portLayout.rad + q.portLayout.rad + s + t ≤ M) :
    defect b p q ≤ 24 * M * (p.size * q.size) := by
  have hp := tp.nonneg
  have hq := tq.nonneg
  have := p.portLayout.rad_nonneg
  have := q.portLayout.rad_nonneg
  have hM : 0 ≤ M := by linarith [b.tpos]
  have tu : (p.prod q).gen.Thread (s+t) := (tp.prod tq).row_equiv (PP.zip ..)
  have r : (p.prod q).portLayout.rad ≤ p.portLayout.rad + q.portLayout.rad :=
    (PortLayout.rad_prod_le ..).trans (max_le (by linarith) (by linarith))

  have A := (abs_le.mp (foil_near b _ tp (M := M) (by linarith))).1
  have B := (abs_le.mp (foil_near b _ tq (M := M) (by linarith))).1
  have C := (abs_le.mp (foil_near b _ tu (M := M) (by linarith))).2
  rw [foil_prod,Gen.total_prod,PP.size_prod] at C
  rw [defect]
  linarith only [C, mul_le_mul_of_nonneg_left A (Nat.cast_nonneg (Fintype.card Y)),
    mul_le_mul_of_nonneg_left B (Nat.cast_nonneg (Fintype.card X)),
    mul_le_mul_of_nonneg_right q.dim_le_size (mul_nonneg p.size_nonneg hM),
    mul_le_mul_of_nonneg_right p.dim_le_size (mul_nonneg q.size_nonneg hM)]
