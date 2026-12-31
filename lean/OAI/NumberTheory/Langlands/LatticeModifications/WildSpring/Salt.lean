module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brine
import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Clip

/-!
# Salting from rational fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace WildSpring

open Wall
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type}

variable {g : Rise l Unit} {D : Diadem g} {z : g.Tags}
attribute [local instance 2000] Rise.sceneSMul

open AG
lemma salts
    (k : Crown D) (ho : g.Ordinary) (hz : D.Fits z)
    (s : l.field.Spring) (n : ℕ) (et : D.stamp.t = s.t n)
    {W : Well (l.setting Unit) (g.scene g.base z)} (vw : W.Valid)
    (X : D.Rig) (d : VDivR X.farm.param) (hd : RealCoeff.Rational d)
    (read : ∀ x y, X.M.read X.r (s.t n) x y d = W.stoneHeight x y) :
    k.Salts W := by
  let i := k.row X (k.ordinary ho _)
  obtain ⟨r,er⟩ := vw.cap_rat
  let u : k.B.Fee i :=
    ((W.cap/2) / k.B.depth i) • VDivR.scalar _
  have ru : RealCoeff.Rational u := by
    have ed : k.B.depth i = Real.log l.ground.p / (s.den n).val := by
      change -Real.log ‖D.stamp.t‖ = _
      rw [et,s.depth]
    let q : ℚ := r / 2 * (s.den n).val
    have eq : W.cap / 2 / k.B.depth i = q := by
      rw [div_eq_iff (k.policy.positive i).ne', ed]
      change W.cap = r * Real.log l.ground.p at er
      rw [er]
      unfold q
      push_cast
      field_simp
    rw [show u = q • VDivR.scalar _ by unfold u; rw [eq, Rat.cast_smul_eq_qsmul]]
    exact (VDivR.eff_scalar _).rational.smul q
  have pos := vw.cap_pos
  have hn : 0 ≤ 2 / W.cap := by positivity
  change k.B.Fee i at d
  refine ⟨(2 / W.cap) • (fun x => max (k.B.fee i (d-u) x) 0),⟨?_,?_⟩,?_⟩
  · exact k.B.costs.smul_mem _ (max_zero_mem k.policy i (hd.sub ru))
  · exact fun _ _ => mul_nonneg hn (le_max_right ..)
  intro x
  rw [k.province_site,map_sub,show k.B.fee i u = _ from k.policy.fee_const ..]
  let a : g.Sites z := fun _ => x
  have de : k.B.fee i d (k.loc z a) =
      W.height (fun _ => x.string false) (fun _ => x.label) := by
    rw [← et] at read
    exact (k.fee_read hz X (k.ordinary ho X) d a).trans
      ((read _ _).trans (vw.stoneHeight_diagram ..))
  rw [Pi.smul_apply, Pi.sub_apply,de,smul_eq_mul,mul_max_of_nonneg _ _ hn,mul_zero]
  congr 1
  field_simp

end WildSpring
end OAI.NumberTheory.Langlands.LatticeModifications
