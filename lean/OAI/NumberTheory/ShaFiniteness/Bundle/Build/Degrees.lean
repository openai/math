module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Anchor
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Continuity

/-!
# Degree continuity, boundedness, sub and quotient
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}


/-- Upper semicontinuity with continuous real perturbation. -/
theorem usc_add_real {X : Type*} [TopologicalSpace X] {d : X → WithBot ℝ}
    (hd : ∀ r : ℝ, IsClosed {x | ↑r ≤ d x})
    {f : X → ℝ} (hf : Continuous f) (r : ℝ) :
    IsClosed {x | ↑r ≤ d x + ↑(f x)} := by
  have e x : ↑r ≤ d x + ↑(f x) ↔ ↑(r - f x) ≤ d x := by
    cases d x with
    | bot => simp
    | coe a => simp [← WithBot.coe_add]
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_)
  intro x hx
  have h : d x < ↑(r - f x) := not_le.mp (fun k => hx ((e x).mpr k))
  obtain ⟨s,hxs,hsx⟩ := exists_between h
  lift s to ℝ using (ne_bot_of_gt hxs)
  refine ⟨_, ?_, (hd s).isOpen_compl.inter
    (isOpen_lt continuous_const (continuous_const.sub hf)),
    not_le.mpr hxs, WithBot.coe_lt_coe.mp hsx⟩
  intro y hy k
  exact hy.1 ((WithBot.coe_lt_coe.mpr hy.2).le.trans ((e y).mp k))

namespace Bundle
variable {W : WC wt} (A : W.Bundle)

def changes : Finset V := (mem_cofinite.mp A.coat.near).toFinset

theorem changes_mem (v) :
    v ∈ A.changes ↔ ¬ A.base v = A.coat.origin v :=
  Set.Finite.mem_toFinset _

theorem deg_on {s} (h : A.changes ⊆ s) (X) :
    A.deg X = W.d A.coat.label X +
      ↑(∑ v ∈ s, wt v * (A.red v X).idx (A.base v) (A.coat.origin v)) := by
  rw [deg, finsum_eq_sum_of_support_subset (s:=s)]
  intro v hv
  exact h ((A.changes_mem v).mpr fun e => hv (by dsimp; rw [e, Tower.Sub.idx_self, mul_zero]))

end Bundle

namespace Anchor
variable {W : WC wt} (R : Anchor W) [R.Law] (A B : W.Bundle)
include R

theorem rank_red (v X) : (A.red v X).rank = len X :=
  Kit.Law.rank_red (K:=R.kit) A.coat.label v X

theorem red_top (v) : A.red v ⊤ = ⊤ :=
  Kit.Law.red_top (K:=R.kit) A.coat.label v

theorem red_bot (v) : A.red v ⊥ = ⊥ :=
  Kit.Law.red_bot (K:=R.kit) A.coat.label v

theorem deg_bot : A.deg ⊥ = 0 := by
  have e : W.d A.coat.label ⊥ = 0 := Kit.Law.d_bot (K:=R.kit) _
  simp [Bundle.deg, e, R.red_bot]

theorem good_top : A.Good ⊤ :=
  (A.good_iff ⊤).mpr (Kit.Law.good_top (K:=R.kit) _)

theorem deg_bdd : ∃ r : ℝ, ∀ X, A.deg X ≤ ↑r := by
  obtain ⟨r,h⟩ := Kit.Law.bdd (K:=R.kit) A.coat.label
  refine ⟨r + ∑ v ∈ A.changes, wt v * gap (A.base v) (A.coat.origin v), fun X => ?_⟩
  rw [A.deg_on (by rfl), WithBot.coe_add]
  exact add_le_add (h X) (WithBot.coe_le_coe.mpr (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (Tower.Sub.idx_le_gap ..) (W.pos v).le))

theorem usc (r : ℝ) : IsClosed {X | ↑r ≤ A.deg X} := by
  simp only [A.deg_on (s:=A.changes) (by rfl)]
  exact usc_add_real (Kit.Law.usc (K:=R.kit) A.coat.label)
    (continuous_finsetSum _ fun v _ =>
      continuous_const.mul (A.skin.continuous_idx_red v (R.rank_red A v) ..)) r

theorem deg_sub (U h) (X : U.sub.Cut) :
    (A.sub U h).deg X = A.deg (U.incl.map X) := by
  rw [Bundle.deg, Bundle.deg]
  refine congrArg₂ (· + ·) (Law.d_sub (R:=R) A.coat.label U ((A.good_iff U).mp h) X)
    (congrArg _ (finsum_congr fun v => congrArg (wt v * ·) ?_))
  exact Tower.Sub.idx_subSub (A.red v U)
    (A.red_mono v (show U.incl.map X ≤ U from Obj.Hom.map_le.mpr fun x _ => x.prop)) (A.base v) (A.coat.origin v)

theorem deg_quot (U h) (X : U.quot.Cut) :
    (A.quot U h).deg X = A.deg (U.proj.comap X) + ↑(-A.price U) := by
  classical
  suffices e : (A.quot U h).deg X + A.deg U = A.deg (U.proj.comap X) by
    rw [← e, h.price, add_assoc, ← WithBot.coe_add, add_neg_cancel,
      WithBot.coe_zero, add_zero]
  let s := (A.quot U h).changes ∪ A.changes
  rw [(A.quot U h).deg_on (s:=s) Finset.subset_union_left,
    A.deg_on (s:=s) Finset.subset_union_right,
    A.deg_on (s:=s) Finset.subset_union_right,
    add_add_add_comm, ← WithBot.coe_add, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Law.d_quot (R:=R) A.coat.label U ((A.good_iff U).mp h) X)
    (congrArg _ (Finset.sum_congr rfl fun v _ => ?_))
  rw [← mul_add]
  have k : U ≤ U.proj.comap X := by simpa using U.proj.comap_mono (bot_le (a:=X))
  exact congrArg (wt v * ·) (eq_sub_iff_add_eq.mp
    (Tower.Sub.idx_quotSub _ (A.red_mono v k) (A.base v) (A.coat.origin v)))

end Anchor
end WC

end OAI.NumberTheory.ShaFiniteness
