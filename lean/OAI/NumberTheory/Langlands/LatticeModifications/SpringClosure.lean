module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpringAPI.Temperate
import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Ink.Ladder
import OAI.NumberTheory.Langlands.Tilt.CpDense

/-!
# Temperance from density
-/



noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands

open WildSpring Wall IntermediateField Polynomial
variable {G : Ground} (F : FieldOver G)

/-- Sufficient if the first parameter generates (algebraically and
topologically), even ignoring the constant field. -/
private theorem from_dense
    (h : Dense {x : F.K | IsAlgebraic (Subfield.closure ({F.scale 1} : Set F.K)) x}) :
    F.Temperate := by
  let τ := F.scale 1
  let I : Ink G.k F.K := ⟨fun _ h => F.norm_constant h, fun hx => F.approx _ hx⟩
  have hd : Dense {x : F.K | IsAlgebraic G.k⟮τ⟯ x} := by
    let E := Subfield.closure ({τ} : Set F.K)
    have he : E ≤ G.k⟮τ⟯.toSubfield := Subfield.closure_le.mpr
      (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self G.k τ))
    let : Algebra E G.k⟮τ⟯ := (Subfield.inclusion he).toAlgebra
    have : IsScalarTower E G.k⟮τ⟯ F.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact h.mono fun _ hx => IsAlgebraic.tower_top _ (show IsAlgebraic E _ from hx)
  intro d
  have hp : 1 < (G.p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : G.p.Prime).one_lt
  have e : ‖τ‖ = (G.p : ℝ)⁻¹ := by simp [τ,F.norm_scale,pRad, Real.rpow_neg (by positivity : (0:ℝ) ≤ G.p)]
  have pos : 0 < ‖τ‖ := e ▸ inv_pos.mpr (zero_lt_one.trans hp)
  have small : ‖τ‖ < 1 := e ▸ inv_lt_one_of_one_lt₀ hp
  have pow (r : ℚ) (n : ℕ) : F.scale r ^ n = F.scale (r*n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,Nat.cast_add,Nat.cast_one,mul_add,mul_one,F.scale_add]
  have root : F.scale ((d:ℕ):ℚ)⁻¹ ^ (d : ℕ) = τ := by
    rw [pow,inv_mul_cancel₀ (by positivity)]
  obtain ⟨p,hp₀,den,next,many,ap⟩ := I.ladder pos small hd root
  let t (i : ℕ) : unitBall F.K := ⟨(p i).t, (p i).high.le⟩
  have ev i (f : G.k[X]) :
      aeval (p i).t f = (aeval (t i) f : unitBall F.K) :=
    aeval_algebraMap_apply F.K (t i) f
  refine ⟨⟨t,fun i => (p i).den,?_,fun i => (p i).high,?_,many,?_,?_⟩,den,hp₀⟩
  · intro i; exact norm_pos_iff.mp (p i).low
  · intro i
    have a := congrArg Real.log (p i).depth
    rw [e, Real.log_inv, Real.log_pow] at a
    rw [eq_div_iff (by positivity),mul_comm,mul_neg]
    exact neg_eq_iff_eq_neg.mpr a
  · intro i
    obtain ⟨f,hf⟩ := next i
    exact ⟨_, Subtype.ext (hf.symm.trans (ev ..))⟩
  · intro x ε hε
    obtain ⟨i,f,hf⟩ := ap x x.prop ε hε
    rw [ev] at hf
    exact ⟨i,f,hf⟩

public theorem springAPI : SpringAPI where
  temperate l := from_dense l.field (Tilt.dense_algebraic_pFlat _)

end OAI.NumberTheory.Langlands.LatticeModifications
