module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.ThresholdLiteral
import OAI.NumberTheory.Langlands.FRep.Unitary
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.ParamRestriction

/-!
# Two details on threshold enlargement

Our result doesn't need an enlargement in the first place! Here
we check plugging in precisely the enlarged representation:
unitary realization, killing real units and time; inverse trace
symmetry for the table application.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RegularPad

open GlobalLanglandsGroup

variable (G : Type) [Group G] [Finite G]

def regular : FRep ℂ G :=
  .of (W := G → ℂ) {
    toFun := fun g => {
      toFun := fun f h => f (g⁻¹ * h)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
    }
    map_one' := LinearMap.ext (fun f => funext (fun h => by
      change f ((1 : G)⁻¹ * h) = f h; simp))
    map_mul' := fun a b => LinearMap.ext (fun f => funext (fun h => by
      change f ((a*b)⁻¹ * h) = f (b⁻¹ * (a⁻¹ * h)); simp [mul_assoc]))
  }

private lemma regular_char_zero {g : G} (hg : g ≠ 1) :
    (regular G).char g = 0 := by
  classical
  let := Fintype.ofFinite G
  change LinearMap.trace ℂ (G → ℂ) _ = 0
  erw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ G)]
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i _
  erw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [Pi.basisFun_repr, Pi.basisFun_apply]
  change (Pi.single i 1 : G → ℂ) (g⁻¹ * i) = 0
  simp [hg]

variable {G} [TopologicalSpace G] [DiscreteTopology G]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

def Prepared [HasLoc K] (X : URep (ZF K e)) :=
  0 < X.dim ∧ (∀ σ, KillsReal X σ) ∧
    (∀ t, X.act (t, 1) = 1) ∧ (∀ g, X.char (g⁻¹) = X.char g)

variable (X : URep (ZF K e)) (q : ZF K e →ₜ* G)

def pad : FRep ℂ (ZF K e) :=
  X.rep.tensor ((regular G).comp q.toMonoidHom)

theorem realizable : ∃ Y : URep (ZF K e), (pad X q).Iso Y.rep := by
  have hc : (regular G).IsContinuous :=
    (FRep.isContinuous_iff_matrix (Module.finBasis ..)).mpr continuous_of_discreteTopology
  exact X.rep_UNITARY.tensor (hc.unitary.comp _ q.continuous)

omit [DiscreteTopology G] in
private theorem kernel {Y : URep (ZF K e)} (hy : (pad X q).Iso Y.rep)
    {g : ZF K e} (hx : X.act g = 1) (hq : q g = 1) : Y.act g = 1 := by
  have h : (pad X q).ρ g = 1 := by
    rw [pad, FRep.ρ_tensor, FRep.ρ_comp]
    change TensorProduct.map (X.act g) ((regular G).ρ (q g)) = _
    rw [hx, hq, map_one]
    exact TensorProduct.map_id
  change Y.rep.ρ g = 1
  obtain ⟨f⟩ := hy
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  have := FRep.Equiv.comm f g x
  rw [h] at this
  exact this.symm

theorem prepares [HasLoc K] {Y : URep (ZF K e)}
    (hx : Prepared X) (hy : (pad X q).Iso Y.rep) : Prepared Y := by
  obtain ⟨nd, re, tm, ch⟩ := hx
  refine ⟨?_, fun σ z h => kernel X q hy (re σ z h) ?_,
    fun t => kernel X q hy (tm t) ?_, fun g => ?_⟩
  · rw [← Y.dim_rep, ← hy.dim, pad, FRep.dim_tensor, X.dim_rep]
    apply Nat.mul_pos nd
    exact Module.finrank_pos (R := ℂ) (M := G → ℂ)
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z.val (n := Nat.card G) Nat.card_pos
    have wn : w ≠ 0 := by
      rintro rfl
      rw [zero_pow Nat.card_pos.ne'] at hw
      exact z.ne_zero hw.symm
    have : Units.mk0 w wn ^ Nat.card G = z := Units.ext hw
    rw [← this, map_pow, map_pow]; exact pow_card_eq_one'
  · have : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
    let f := q.comp (.inl _ _)
    change f t = 1
    simpa using (isPreconnected_range f.continuous).subsingleton
      (Set.mem_range_self t) (Set.mem_range_self 1)
  · rw [← Y.char_rep, ← hy.char, pad, FRep.char_tensor,
      Pi.mul_apply, Pi.mul_apply, X.char_rep, ch]
    congr 1
    change (regular G).char (q (g⁻¹)) = (regular G).char (q g)
    rw [map_inv]
    by_cases h : q g = 1
    · rw [h, inv_one]
    · rw [regular_char_zero G (inv_ne_one.mpr h), regular_char_zero G h]

lemma inv_of_self_dual (h : X.rep.dual.Iso X.rep) (z) :
    X.char (z⁻¹) = X.char z := by
  rw [← X.char_rep, ← X.rep.char_dual, h.char]

lemma omit_time [HasLoc K] (h : Prepared X) (z) :
    X.act z = X.act (1, z.2) := by
  have : (z.1, 1) * (1, z.2) = z := Prod.ext (mul_one _) (one_mul _)
  conv_lhs => rw [← this, map_mul, h.2.2.1, one_mul]

lemma eventually_good [Stabilizers K] [PrimeDistribution K] :
    ∀ᶠ v in Filter.cofinite, goodAt K e v {k | X.act (1, k) = 1} := by
  filter_upwards [X.toParam.eventually_goodAt] with v hv
  intro x hx k hk
  have hm : (1, k) ∈ X.toParam.ker := hv x hx k hk
  rw [Param.ker_eq_of_iso _ _ X.rep_toParam] at hm
  exact hm

end OAI.NumberTheory.Langlands.GaloisReciprocity.RegularPad
