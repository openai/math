module

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.Approximation
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ

/-!
# Ultrafilter refinement and scalar extension

Reindex the auxiliary field along a refinement of the ultrafilter. Comparing the two
embeddings at the center bounds the discrepancy on the refined index set.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open ArithmeticPlane MovingFlags Filter

variable {ι J : Type} [Fintype ι] [Fintype J]
  {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
  {U : Ultrafilter ℕ} {D : Type*} {u : Ultrafilter D}

structure Focus (P : ApproxData J y z U) (u : Ultrafilter D) where
  a : D → ℕ
  tendsto : Tendsto a u U

namespace Focus

variable {P : ApproxData J y z U} (t : Focus P u)

structure Fits (k s : LogScale u) : Prop where
  high : ∀ i, k.height i = (P.k (t.a i) : ℝ)
  low : ∀ᶠ i in u, k.height i ^ (1 - P.η) ≤ s.height i

/-- Reindexing the germ ring along the probe refinement. -/
def rho {A : Type*} [Semiring A] : UltraGerm U A →+* UltraGerm u A where
  toFun x := x.compTendsto t.a t.tendsto
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by
    induction x using Germ.inductionOn
    induction y using Germ.inductionOn
    rfl
  map_mul' x y := by
    induction x using Germ.inductionOn
    induction y using Germ.inductionOn
    rfl

/-- Re-focussed predicting field. -/
def see : P.M →+* UltraGerm u ℂ :=
  t.rho.comp P.M.subtype

lemma see_eq (x : P.M) :
    t.see x = t.rho x.val := rfl

lemma rho_fleck {A : Type*} [Semiring A] (f : ℕ → A) :
    t.rho (seqGerm U f) = seqGerm u (f ∘ t.a) := rfl

def p : UltraGerm u ℤ := seqGerm u (fun i => (P.p (t.a i) : ℤ))
def W := matrixGerm u (P.W ∘ t.a)

lemma p_eq : glow u t.p = seqGerm u (fun i => (P.p (t.a i) : ℂ)) := by
  refine Germ.coe_eq.mpr (.of_forall fun i => ?_)
  exact Int.cast_natCast _

variable {k s : LogScale u}

/-- Errors allowed by the premise are tiny even at the thermal scale. -/
lemma tiny {A : Type*} [Norm A] {x : D → A}
    (err : ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (-((P.k (t.a i) : ℝ)^(1+P.η))))
    (high : ∀ i, k.height i = (P.k (t.a i) : ℝ)) :
    k.Tiny (seqGerm u x) := by
  rw [LogScale.tiny_seqGerm]
  intro c _
  filter_upwards [err,
    k.grows.eventually (eventually_gt_atTop 0),
    ((tendsto_rpow_atTop P.margin.1).comp k.grows).eventually (eventually_ge_atTop c)]
    with i h pos ge
  refine h.trans (Real.exp_le_exp.mpr ?_)
  rw [← high, neg_mul, neg_le_neg_iff, Real.rpow_add pos, Real.rpow_one, mul_comm c]
  exact mul_le_mul_of_nonneg_left ge pos.le

lemma close (high : ∀ i, k.height i = (P.k (t.a i) : ℝ)) (w : K) :
    k.Tiny (t.see (P.lift w) - constGerm u (w : ℂ)) := by
  rw [see_eq,P.lift_eq]
  refine t.tiny (x:=fun i => P.eval w (t.a i) - (w : ℂ)) ?_ high
  filter_upwards [t.tendsto.eventually (P.close w)] with i hi
  rw [← dist_eq_norm_sub]
  exact hi 0 1 (P.center _)

lemma mild (h : t.Fits k s) (x : P.M) : s.Mild (t.see x) := by
  rw [see_eq]
  obtain ⟨x,hx⟩ := x
  induction x using Germ.inductionOn
  rename_i x
  change s.Mild (seqGerm u (x ∘ t.a))
  rw [LogScale.mild_seqGerm]
  refine ⟨1,one_pos,?_⟩
  filter_upwards [t.tendsto.eventually (P.tame x hx), h.low] with i hi hl
  refine hi.trans (Real.exp_le_exp.mpr ?_)
  rwa [one_mul, ← h.high]

lemma p_small (high : ∀ i, k.height i = (P.k (t.a i) : ℝ)) : k.log.Sub t.p := by
  rw [p,LogScale.sub_log]
  intro c hc
  filter_upwards [t.tendsto.eventually (P.p_small c hc)] with i hi
  simpa [high] using hi

lemma W_small (high : ∀ i, k.height i = (P.k (t.a i) : ℝ)) : k.log.All .sub t.W := by
  intro i j
  change k.log.Sub (seqGerm u (fun a => P.W (t.a a) i j))
  rw [LogScale.sub_log]
  intro c hc
  filter_upwards [t.tendsto.eventually (P.W_small c hc)] with b hb
  simpa [high,Int.norm_eq_abs] using hb i j

lemma p_inv : k.log.Sub ((glow u t.p)⁻¹) := by
  rw [p_eq]
  change k.log.Sub (seqGerm u (fun i => (P.p (t.a i) : ℂ)⁻¹))
  refine k.log.sub_of_bounded 1 (.of_forall fun i => ?_)
  rw [norm_inv,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast P.pos _)

/-- Marked denominator also in the predicting field. -/
def den (P : ApproxData J y z U) : P.M := ⟨_,P.p_mem⟩

lemma see_den : t.see (den P) = glow u t.p := t.p_eq.symm

lemma den_ne (P : ApproxData J y z U) : den P ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := (Germ.coe_eq.mp (congrArg Subtype.val h)).exists
  exact Nat.cast_ne_zero.mpr (P.pos i).ne' hi

lemma see_W :
    t.W.map (glow u) = t.see (den P) • P.Q.map t.see := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.map_apply,
    see_den,p_eq,see_eq,P.Q_eq]
  refine Germ.coe_eq.mpr (.of_forall fun n => ?_)
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (P.pos _).ne')).symm

/-- Pivot projection. -/
def proj [DecidableEq ι] (P : ApproxData J y z U) (R : Type*) [Semiring R] :
    Matrix J (Option ι) R :=
  (1 : Matrix _ _ R).submatrix P.pivot id

lemma proj_map [DecidableEq ι] (P : ApproxData J y z U)
    {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    (proj P R).map f = proj P S := by
  ext; simp [proj,Matrix.one_apply,apply_ite f]

lemma proj_left [DecidableEq ι] [DecidableEq J] (P : ApproxData J y z U) :
    proj P P.M * P.Q = 1 := by
  ext i j : 1
  change ((1 : Matrix (Option ι) (Option ι) P.M) * P.Q) (P.pivot i) j = _
  rw [Matrix.one_mul,Matrix.one_apply]
  apply Subtype.ext
  rw [P.Q_eq]
  by_cases h : i = j
  · rw [ite_eq_left h,h]
    refine Germ.coe_eq.mpr (.of_forall fun n => ?_)
    simp [P.diag, (P.pos n).ne']
  · rw [ite_eq_right h]
    refine Germ.coe_eq.mpr (.of_forall fun n => ?_)
    simp [P.offdiag n h]

end Focus
end OAI.NumberTheory.Transcendence.Schanuel.JetBound
