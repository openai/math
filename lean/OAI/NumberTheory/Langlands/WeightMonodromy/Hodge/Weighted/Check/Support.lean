module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Statement
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Central
public import OAI.NumberTheory.Langlands.FRep.FRepFactors
public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf
import OAI.NumberTheory.Langlands.CompletelySplitBasic
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.FRep.GlobalRes
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.OpenNumberField

/-!
# Fidelity check: sample, support and Frobenius lift
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Check

set_option autoImplicit false

open _root_.Filter

section

variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Field F] [Field F'] [NumberField F] [NumberField F']
  (r : ClosureHom F F') {ι : Type} [Fintype ι]
  (X : ι → FRep (QpBar p) (AbsGal F)) (c : ι → QpBar p)

/-- Specialize N to the normal closure of F'/ℚ. -/
theorem sample_exact (N : Type) [Field N] [NumberField N]
    (hX : ∀ i, (X i).FinitelyRamified) :
    Sample r {v | v.q = v.p.val ∧ v.p.val ≠ p ∧ (∀ i, (X i).UnramifiedAt v) ∧
      (v.restrict (algebraMap ℚ F)).UnramOf (algebraMap ℚ N) ∧ ExtendsAt r v} := by
  have high := FinPlace.tendsto_q_cofinite (F := F) |>.eventually (eventually_gt_atTop p)
  have good : ∀ᶠ v in cofinite, ∀ i, (X i).UnramifiedAt v := eventually_all.mpr hX
  have safe := (FinPlace.tendsto_restrict (algebraMap ℚ F)).eventually
    (FinPlace.almost_every_unram (algebraMap ℚ N))
  refine ⟨fun _ h => h.1, eventually_degreeOne_iff.mpr ?_⟩
  filter_upwards [high, good, safe] with v hp hv hs eq
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨eq, (eq ▸ hp.ne'), hv, hs, h⟩⟩

variable {r X c} {W : FRep (QpBar p) (AbsGal F')}

theorem coeff_reg (hc : ∀ i, (X i).IsContinuous) (hf : ∀ i, (X i).FinitelyRamified)
    (s : W.Simple) (h : coeff r X c W ≠ 0) :
    W.IsContinuous ∧ W.FinitelyRamified := by
  obtain ⟨i, hi⟩ : ∃ i, W.homDim ((X i).galRes r) ≠ 0 := by
    by_contra! z
    simp [coeff, z] at h
  have e := s.embeds_iff.mpr (Nat.pos_of_ne_zero hi)
  exact ⟨((hc i).galRes r).of_embeds e, ((hf i).galRes r).of_embeds e⟩

theorem restrict_ss {V : FRep (QpBar p) (AbsGal F)}
    (h : V.Semisimple) : (V.galRes r).Semisimple :=
  (V.semisimple_comp_iff_of_finiteIndex r.galMap.toMonoidHom).mpr h

theorem coeff_eq [DecidableEq (FRep.Irr (QpBar p) (AbsGal F'))]
    (hs : ∀ i, (X i).Semisimple) (s : W.Simple) :
    coeff r X c W = ∑ i, c i * (((X i).galRes r).factors.count (W.irr s)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(restrict_ss (r := r) (hs i)).count_eq_homDim _]
  have eq := W.out_cl.homDim (.refl ((X i).galRes r))
  exact congrArg (fun n : ℕ => c i * n) eq.symm

end

open Central

/-- At good places, central-form values do not depend on Frobenius lift choices. -/
theorem value_eq {k F : Type} [Field k] [Field F] [NumberField F]
    {V : FRep k (AbsGal F)} {τ : imageAlgebra V →ₗ[k] k} (ht : Test V τ)
    (v : FinPlace F) (good : V.UnramifiedAt v)
    (c : ClosureHom F v.Comp) (e : c.base = algebraMap F v.Comp)
    (σ : AbsGal v.Comp) (d : AbsGal.degree _ σ = Multiplicative.ofAdd 1) :
    τ (action V (c.galMap σ)) = τ (action V v.aFrob) := by
  obtain ⟨g, rfl⟩ := v.loc.exists_auto c e.symm
  rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, map_mul, ht.central,
    ← map_mul, mul_inv_cancel_left]
  congr 1
  apply Subtype.ext
  exact FRep.Unramified.eq_of_degree good (d.trans (AbsGal.degree_aFrob _).symm)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Check
