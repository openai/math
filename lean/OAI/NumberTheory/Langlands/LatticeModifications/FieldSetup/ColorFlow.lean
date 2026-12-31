module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Glaze
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tooth
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered

/-! # Continuity in the color variable -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)
  (v : S.clock.Variant)

lemma power_eq (x y) : (S.dial x v).power = (S.dial y v).power := by
  rcases v with _|⟨⟨i,b⟩|⟨i,b⟩⟩ <;> rfl

lemma mult_eq (x y) {b} (i : S.Tooth b) :
    (S.dial x v).mult i = (S.dial y v).mult i := by
  rw [Dial.mult,Dial.mult,power_eq S v x y]

lemma continuous_time {b} (i : S.Tooth b) :
    Continuous fun x => (S.dial x v).time i := by
  unfold Dial.time
  cases i.jump with
  | none => exact S.continuous_extra ..
  | some j => exact (continuous_apply j).comp (S.continuous_color _)

lemma continuous_jump (i) : Continuous fun x => (S.dial x v).color i :=
  (continuous_apply i).comp (S.continuous_color _)

lemma continuous_mult {b} (i : S.Tooth b) : Continuous fun x => ((S.dial x v).mult i : ℝ) :=
  continuous_const.congr (fun x => congrArg Nat.cast (S.mult_eq v 0 x i))

lemma continuous_fee (b : Option S.clock.Aux) :
    Continuous fun x => b.elim (S.dial x v).mainR (S.dial x v).auxR := by
  simp_rw [Dial.expense_eq]
  refine (continuous_finsetSum _ (fun _ _ => (S.continuous_mult ..).mul
    ((S.continuous_time ..).sub continuous_const))).add (Continuous.div_const ?_ _)
  cases b
  · exact (continuous_finsetSum _ (fun _ _ => S.continuous_jump ..)).sub
      (continuous_finsetSum _ (fun _ _ => S.continuous_jump ..))
  · exact (S.continuous_jump ..).sub (S.continuous_jump ..)

lemma continuous_scale (b : Option S.clock.Aux) :
    Continuous fun x => b.elim (S.dial x v).mainScale (S.dial x v).auxR := by
  cases b
  · exact (S.continuous_fee v none).sub (continuous_const (y:=S.loss))
  · rename_i i
    exact S.continuous_fee v (some i)

lemma continuous_bias (step) : Continuous fun x => (S.dial x v).bias step :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (S.continuous_jump ..))

lemma continuous_base : Continuous fun x => Cursor.base (S.dial x v) := by
  cases isEmpty_or_nonempty S.Leg
  · exact (continuous_const (y:=Cursor.base (S.dial 0 v))).congr fun x =>
      congrArg (fun f : S.Leg → ℝ => sInf (Set.range f)) (Subsingleton.elim ..)
  · let f : S.Leg → S.clock.Color → ℝ := fun i x => (S.dial x v).t₁ i
    have hf i : Continuous (f i) := S.continuous_jump ..
    refine (Continuous.finset_inf' Finset.univ_nonempty (fun i _ => hf i)).congr fun x => ?_
    rw [Finset.inf'_apply,Finset.inf'_univ_eq_ciInf]
    rfl

lemma continuous_zeroHour (b) : Continuous fun x => (S.dial x v).zeroHour b := by
  cases b
  · exact S.continuous_base _
  · exact S.continuous_jump ..

lemma finite_steps : Finite (Step S.n S.Emb) := by
  let f : Step S.n S.Emb → S.Emb × Bool × Fin (S.n+1) :=
    fun g => (g.factor,g.down,⟨g.rank,Nat.lt_succ_iff.mpr g.rank_le⟩)
  exact Finite.of_injective f (fun _ _ h => Step.ext
    (congrArg Prod.fst h) (congrArg (·.2.1) h) (congrArg (·.2.2.val) h))

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
