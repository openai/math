module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Factors
import OAI.NumberTheory.Langlands.LatticeModifications.StepCost
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ticks
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue

/-!
# Scalar normalization for the rational character

Use the norm-of-det character on
the **original G walk with one jump (the onset) per leg**,
not on the standard component of W sub-stepped through the leg.
The latter needs the read interval (e.g., at a down leg it's
dual that steps first). This is a separate normalization from
the actual W mean.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate

open Digit MGL Coil

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {s : Bool}

/-- Log covolume of the character at a vertex:
negative log norm for the adelic frame, plus endpoint-relative-to-frame
valuation in folded units. -/
def cantus (X : l.Plate a s) (d : S.Dial) (i) :=
  -(logDet (X.adjusted d)).toAdd + logP p * vertexDeg (X.vertex i)

variable {X : l.Plate a s}

lemma cantus_zero (hx : X.Realized) (d : S.Dial) :
    X.cantus d 0 = X.cantus d (Fin.last _) := by
  obtain ⟨_, x, h⟩ := hx
  have g := x.start
  rw [← h.vertex, ← h.vertex, Tags.twist_mk] at g
  rw [cantus, cantus, vertexDeg_eq, g, vertexDeg_eq]
  simp_rw [Coset.redDegree_mk_Fr]
  let := Fintype.ofFinite S.Emb
  simp_rw [finsum_eq_sum_of_fintype]
  congr 3
  refine Eq.trans ?_ (Equiv.sum_comp l.perm.symm _)
  refine Finset.sum_congr rfl (fun e _ ↦ ?_)
  exact deg_twist 1 _

lemma cantus_jump (hx : X.Realized) (d : S.Dial) (i : (a.profile s).Leg) :
    X.cantus d i.succ - X.cantus d i.castSucc =
      logP p * -(a.step ((a.arr s).legEquiv i)).charge := by
  rw [cantus, cantus, hx.cost_leg]
  push_cast
  ring

lemma cantus_end (X : l.Plate a s) (d : S.Dial) :
    X.cantus d (Fin.last _) = ∑ i, -(a.step i).charge * d.t₁ i := by
  rw [cantus, adjusted, map_mul, logDet_split]
  change -(X.adjust d + (logDet X.h).toAdd) + _ = _
  unfold adjust degree Dial.bias
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  ring

lemma cantus_balance (hx : X.Realized) :
    ∑ i, (-(a.step i).charge : ℝ) = 0 := by
  let d : S.Dial := ⟨0, 0, 0⟩
  apply mul_left_cancel₀ (logP_pos p).ne'
  rw [mul_zero, Finset.mul_sum, ← Equiv.sum_comp (a.arr s).legEquiv]
  simp_rw [← cantus_jump hx d]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  have h := (Fin.sum_univ_succ (X.cantus d)).symm.trans (Fin.sum_univ_castSucc _)
  rw [cantus_zero hx, add_comm] at h
  exact add_right_cancel h

/-- Periodic log covolume with the onset convention. Sum of
steps, using After to make sense on any turn. -/
def chant (X : l.Plate a s) (d : S.Dial) (u : ℝ) :=
  X.cantus d (Fin.last _) -
    logP p * ∑ j, (-(a.step j).charge : ℝ) * after p (d.t₁ j) u

lemma chant_mean (hx : X.Realized) (d : S.Dial) (j) :
    Totals p (fun u => X.chant d (u + j)) 0 := by
  have h := Totals.sum (fun i => (totals_after_add p (d.t₁ i) j).mul (-(a.step i).charge))
  have eq : (∑ i, -(a.step i).charge * (d.t₁ i - j + logP p)) = X.cantus d (Fin.last _) := by
    rw [cantus_end]
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.sum_mul, cantus_balance hx, zero_mul, zero_mul, add_zero, sub_zero]
  rw [eq] at h
  simpa only [sub_self, chant] using (Totals.const p (X.cantus d (Fin.last _))).sub (h.mul (logP p))

lemma exists_onset {d : S.Dial} (hd : Cursor.Ready (a.arr s) p d) (u) :
    ∃ k i, Cursor.At (a.arr s) p d.t₁ u k i :=
  ⟨_, _, hd.at_vertex (fun i => ⟨le_rfl, hd.leg i⟩) u⟩

lemma chant_at (hx : X.Realized) {d : S.Dial} {u k i}
    (hat : Cursor.At (a.arr s) p d.t₁ u k i) :
    X.chant d u = X.cantus d i := by
  rw [chant, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add]
  let f (j) := X.cantus d (max i j)
  have edge : X.cantus d (Fin.last _) - X.cantus d i = ∑ j, (f (Fin.succ j) - f j.castSucc) := by
    rw [Finset.sum_sub_distrib]
    have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc _)
    rw [show f 0 = _ from congrArg (X.cantus d) (max_eq_left (Fin.zero_le i)),
        show f (Fin.last _) = _ from congrArg (X.cantus d) (max_eq_right (Fin.le_last i))] at h
    linarith
  rw [edge]
  conv_rhs =>
    arg 2
    rw [← sub_zero (∑ _, _), ← zero_mul (k : ℝ), ← cantus_balance hx, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Equiv.sum_comp (a.arr s).legEquiv]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hat]
  dsimp only [f]
  split
  · rename_i hj
    rw [max_eq_left (show j.succ ≤ i from hj),
      max_eq_left (show j.castSucc ≤ i from hj.le)]
    simp
  · rename_i hj
    have g := le_of_not_gt hj
    rw [max_eq_right (show i ≤ j.succ from Nat.le_succ_of_le g),
      max_eq_right (show i ≤ j.castSucc from g)]
    rw [cantus_jump hx]
    push_cast; ring

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate
