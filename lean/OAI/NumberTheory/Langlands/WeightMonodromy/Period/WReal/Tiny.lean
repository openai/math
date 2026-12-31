module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.Ink
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import Mathlib.FieldTheory.Galois.Infinite
import OAI.NumberTheory.Langlands.RingHom.Continuous
import OAI.NumberTheory.Langlands.PadicLocalField

/-!
# Small fields of near - invariance
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal

open Langlands

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Adic

@[expose] public def Small {p : ℕ} [Fact p.Prime] [Theory]
    (x : RingB p) (h n : ℕ) : Prop :=
  ∃ M : IntermediateField ℚ_[p] (QpBar p),
    FiniteDimensional ℚ_[p] M ∧ Module.finrank ℚ_[p] M ≤ n ∧
    ∀ i ∈ M.fixingSubgroup, High 1 (i • x - x) h

lemma small {p : ℕ} [Fact p.Prime] [Theory] {x : RingB p} {h n : ℕ}
    {C : Type} [Finite C] (c : Gp p → C) (hn : Nat.card C ≤ n)
    (hc : ∀ a b, c a = c b → High 1 ((a⁻¹ * b) • x - x) h) :
    Small x h n := by
  have h1 : (1 : ℝ) ∈ Region.allPlus := (zero_lt_one : (0:ℝ)<1)
  let H : Subgroup (Gp p) := {
    carrier := {a | High 1 (a • x - x) h}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [mul_smul]
      exact (show High _ _ _ by simpa [smul_sub] using hb.galois h1 a).trans ha
    inv_mem' := by
      intro a ha
      simp only [Set.mem_ofPred_eq] at ha ⊢
      exact High.symm (by simpa [smul_sub] using ha.galois h1 a⁻¹)
  }
  have hi : Function.Injective (fun a : Gp p ⧸ H => c a.out) := by
    intro a b hab
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
    exact hc _ _ hab
  have hcl : IsClosed (H : Set (Gp p)) :=
    isClosed_le ((B.continuous_gauss 1).comp
      ((continuous_id.smul continuous_const).sub continuous_const)) continuous_const
  let M := IntermediateField.fixedField H
  have he : M.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hcl⟩
  have hd : Module.finrank ℚ_[p] M = Nat.card (Gp p ⧸ H) := by
    rw [M.finrank_eq_fixingSubgroup_index, he]
    rfl
  have := Finite.of_injective _ hi
  exact ⟨M, .of_finrank_pos (hd.symm ▸ Nat.card_pos),
    hd.trans_le ((Nat.card_le_card_of_injective _ hi).trans hn),
    fun _ ha => (show _ ∈ H by rwa [← he])⟩

variable (P : Spread) (S : Sheet P.E (AbsGal P.F) P.d)
variable [NormedAlgebra ℚ_[P.p] S.K]

def ich (a : S.O) (i : I P.p S.K) : ℤ_[P.p] :=
  ⟨(basis P.p S.K).coord i a, basis_coord P.p S.K i a.2⟩

lemma ich_sum (a : S.O) :
    ∑ i, zinc P.p S (ich P S a i) * tooth P.p S i = a := by
  apply Subtype.ext
  change S.ι _ = a.val
  simp only [map_sum, map_mul]
  simpa only [Algebra.smul_def] using! (basis P.p S.K).sum_repr a

lemma red {h : ℕ} {a b : ℤ_[P.p]} (e : PadicInt.toZModPow h a = PadicInt.toZModPow h b) :
    (P.p : ℤ_[P.p]) ^ h ∣ a - b := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]

lemma agree {h : ℕ} {a b : S.O}
    (e : ∀ i, PadicInt.toZModPow h (ich P S a i) = PadicInt.toZModPow h (ich P S b i)) :
    (P.p : S.O) ^ h ∣ a - b := by
  rw [← ich_sum P S a, ← ich_sum P S b, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  simpa only [map_pow, map_natCast, map_sub] using map_dvd (zinc P.p S) (red P (e i))

@[expose] public def Quiet (z : Tilt P.p (Cp P.p)) (h : ℕ) (i : AbsGal P.L) : Prop :=
  (∀ j k, (P.p : S.O) ^ h ∣ (S.A (P.loc.galMap i) - 1) j k) ∧
  (P.p : ℤ_[P.p]) ^ h ∣ Tilt.kummer z (P.base.galMap i)

variable {P} {z : Tilt P.p (Cp P.p)}

omit [NormedAlgebra ℚ_[P.p] S.K] in
lemma quiet (hz : z ≠ 0)
    (fixed : ∀ i, P.base.galMap i • z.sharp = z.sharp)
    (h : ℕ) (i j : AbsGal P.L)
    (ha : ∀ l m, (P.p : S.O) ^ h ∣ (S.A (P.loc.galMap j) - S.A (P.loc.galMap i)) l m)
    (hk : (P.p : ℤ_[P.p]) ^ h ∣ Tilt.kummer z (P.base.galMap j) - Tilt.kummer z (P.base.galMap i)) :
    Quiet P S z h (i⁻¹*j) := by
  constructor
  · intro l m
    rw [map_mul, map_mul, show (1 : BoxMat P.d S.O) =
        S.A (P.loc.galMap i⁻¹) * S.A (P.loc.galMap i) from by
          rw [← map_mul, ← map_mul]; simp, ← mul_sub]
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right (ha r m) _
  · have hone : Tilt.kummer z (P.base.galMap i⁻¹ * P.base.galMap i) = 0 := by
      rw [← map_mul, inv_mul_cancel, map_one, Tilt.kummer_one hz]
    rw [map_mul, ← sub_zero (Tilt.kummer ..), ← hone, Tilt.kummer_mul hz (fixed _) (fixed _),
      Tilt.kummer_mul hz (fixed _) (fixed _), add_sub_add_left_eq_sub, ← mul_sub]
    exact dvd_mul_of_dvd_right hk _

omit [NormedAlgebra ℚ_[P.p] S.K] in
lemma decomp (a : Gp P.p) :
    ∃ i, Quotient.out (a : Gp P.p ⧸ P.base.range) * P.base.galMap i = a := by
  obtain ⟨i, e⟩ := QuotientGroup.eq.mp (QuotientGroup.out_eq' (a : Gp P.p ⧸ P.base.range))
  change P.base.galMap i = _ at e
  exact ⟨i, by rw [e, mul_inv_cancel_left]⟩

abbrev Code (h : ℕ) :=
  (Gp P.p ⧸ P.base.range) × ZMod (P.p ^ h) ×
    (Fin P.d → Fin P.d → I P.p S.K → ZMod (P.p ^ h))

public theorem tiny [Theory] (hz : z ≠ 0)
    (fixed : ∀ i, P.base.galMap i • z.sharp = z.sharp) :
    ∃ C : ℕ, ∀ (h : ℕ) (x : RingB P.p),
      (∀ i, Quiet P S z h i → High 1 (P.base.galMap i • x - x) h) →
      Small x h (P.p ^ (C * (h + 1))) := by
  have := P.base.finiteIndex_range
    (P.base.base.finite_of_continuous_local P.isometry_base.continuous)
  let m := Nat.card (Gp P.p ⧸ P.base.range)
  let n := 1 + Module.finrank ℚ_[P.p] S.K * P.d * P.d
  refine ⟨m + n, fun h x hx => ?_⟩
  choose i hi using decomp (P := P)
  let c (a : Gp P.p) : Code S h :=
    (a, PadicInt.toZModPow h (Tilt.kummer z (P.base.galMap (i a))),
      fun j k l => PadicInt.toZModPow h (ich P S (S.A (P.loc.galMap (i a)) j k) l))
  refine small c ?_ ?_
  · have hp := (Fact.out : P.p.Prime).two_le
    calc
      _ = m * (P.p ^ h) ^ n := by
        simp [Code, m, n, I, Nat.card_eq_fintype_card, pow_add, pow_mul]
      _ ≤ P.p ^ m * (P.p ^ h) ^ n := by
        gcongr
        exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  · intro a b e
    obtain ⟨e1, e2, e3⟩ : _ ∧ _ ∧ _ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    rw [← hi a, ← hi b, e1, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
      ← map_inv, ← map_mul]
    exact hx _ (quiet S hz fixed h _ _
      (fun j k => agree P S fun l => congrFun (congrFun (congrFun e3.symm j) k) l)
      (red P e2.symm))

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal
