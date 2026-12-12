module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.Separators
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs
import OAI.NumberTheory.Transcendence.Groups.Affine.Units
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Determinants in the presence of a Tate summand

We will repeatedly work with the system `X.sum t`, where `t` plays the
role of **dual** Tate and thus has weight 1 under the first Hodge
cocharacter. Here we set up the separator character law for it, and
give a non-effective application: under the conclusions of G, the
determinant of the period of X agrees with a power of the Tate period
up to an algebraic factor.
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence

namespace Groups

class RegularMu : Prop where
  regular {n : Type} [DecidableEq n] [Fintype n] (M : MHS n) : Regular M.mu

end Groups

open Groups

namespace MumfordTate.Round

variable {n : Type} [DecidableEq n] [Fintype n]

variable {K : IntermediateField ℚ ℂ} {I : Type*}

lemma CharacterLaw.det_zpow {G : Subgroup (GL n ℂ)} {e : n}
    (h : CharacterLaw G e 0) (ht : Tate G e) :
    ∃ z : ℤ, ∀ g ∈ G, g.val.det = tau e g ^ z := by
  obtain ⟨s,r,hh⟩ := h.det
  refine ⟨(r : ℤ) - s, fun g hg => ?_⟩
  rw [zpow_sub₀ (ht.nonzero hg), zpow_natCast, zpow_natCast,
    eq_div_iff (pow_ne_zero s (ht.nonzero hg))]
  simpa using hh g hg

lemma characterLaw_of_mt [RatGenMHS] [RegularMu]
    {Y : RSys K I n} {h : HT → I} (hY : Y.IsMHS h)
    {G : Subgroup (GL n ℂ)} (hG : ZClosed (SetLike.coe G))
    (hQ : DefinedOver ℚ (SetLike.coe G))
    {e : n} (ht : Tate G e)
    (hm : ∀ s, tau e (Y.T (h (s,1))) = (s : ℂ))
    (hle : Y.mt h ≤ G) {k : ℕ} (hk : ∀ g ∈ G, g ^ (k+1) ∈ Y.mt h) :
    CharacterLaw G e k := by
  obtain ⟨M,hM⟩ := hY
  simp_rw [hM.act] at hm
  rw [hM.mt_eq] at hle hk
  rw [RatGenMHS.eq] at hk
  exact characterLaw_of_generation
    (fun _ hf h1 hne => hf.exists_zpow hne h1)
    hG hQ ht M.mu (fun s => hle (M.action_mem_mt (s,1))) (RegularMu.regular M)
    hm k hk

lemma tau_glSum (p : GL n ℂ × GL Unit ℂ) :
    tau (.inr ()) (glSum p) = p.2.val.det :=
  (det_unique p.2.val).symm

lemma tau_glSum_mul (p : GL n ℂ × GL Unit ℂ) (x : GL (n ⊕ Unit) ℂ) :
    tau (.inr ()) (glSum p * x) = tau (.inr ()) (glSum p) * tau (.inr ()) x := by
  simp [tau, glSum_val, mul_apply, Fintype.sum_sum_type]

section

variable (X : RSys K I n) (t : RSys K I Unit)

lemma tate_sum : Tate (X.sum t).group (.inr ()) := by
  intro g hg
  obtain ⟨p,_,rfl⟩ := (X.mem_group_sum t).mp hg
  exact tau_glSum_mul p

lemma tate_sum_mt (h : HT → I) : Tate ((X.sum t).mt h) (.inr ()) :=
  fun _ hg => tate_sum X t _ ((X.sum t).mt_le_group h hg)

lemma tau_sum_P_ne : tau (.inr ()) (X.sum t).P ≠ 0 := by
  rw [RSys.sum_P, tau_glSum]
  exact t.P.det.ne_zero

lemma tau_sum_inverse_ne : tau (.inr ()) ((X.sum t).P⁻¹) ≠ 0 := by
  rw [RSys.sum_P, ← map_inv, tau_glSum]
  exact t.P⁻¹.det.ne_zero

/-- First Hodge cocharacter acts by weight 1 on t. -/
def PositiveTate (h : HT → I) : Prop :=
  ∀ s, gl1 (t.T (h (s,1))) = s

variable {t} {h : HT → I}

lemma positiveTate_dual (ht : t.TateAction h) : PositiveTate t.dual h := by
  intro s
  rw [RSys.dual_T, glDual_unit, map_inv, ht]
  simp

lemma tau_sum_hodge (ht : PositiveTate t h) (s) :
    tau (.inr ()) ((X.sum t).T (h (s,1))) = (s : ℂ) :=
  congrArg Units.val (ht s)

variable [RatGenMHS] [RegularMu]

lemma characterLaw_group (ht : PositiveTate t h)
    (hm : (X.sum t).IsMHS h) {k : ℕ}
    (hk : ∀ g ∈ (X.sum t).group, g ^ (k+1) ∈ (X.sum t).mt h) :
    CharacterLaw (X.sum t).group (.inr ()) k :=
  characterLaw_of_mt hm (X.sum t).zClosed_group (X.sum t).definedOver_group
    (tate_sum X t) (tau_sum_hodge X ht) ((X.sum t).mt_le_group h) hk

lemma characterLaw_mt (ht : PositiveTate t h)
    (hm : (X.sum t).IsMHS h) :
    CharacterLaw ((X.sum t).mt h) (.inr ()) 0 :=
  characterLaw_of_mt hm ((X.sum t).zClosed_mt h) ((X.sum t).definedOver_mt h)
    (tate_sum_mt X t h) (tau_sum_hodge X ht) le_rfl (by simp)

end

variable [RatGenMHS] [RegularMu]

/-- Determinant formula on the entire component after adjoining a Tate slot. -/
lemma exists_det_formula (X : Sys K n) {t : Sys K Unit}
    (ht : PositiveTate t RI.hod)
    (hm : (X.sum t).IsMHS RI.hod)
    (hc : (X.sum t).TorsorComparison) :
    ∃ (z : ℤ) (c : qbar), (c : ℂ) ≠ 0 ∧
      ∀ q ∈ zClosureOver qbar {(X.sum t).P}, q.val.det = (c : ℂ) * tau (.inr ()) q ^ z := by
  obtain ⟨z,hz⟩ :=
    (characterLaw_mt X ht hm).det_zpow (tate_sum_mt X t _)
  let P := (X.sum t).P
  let e : n ⊕ Unit := .inr ()
  let c := P.val.det / tau e P ^ z
  have he : tau e P ≠ 0 := tau_sum_P_ne X t
  have hcP : P.val.det = c * tau e P ^ z :=
    (div_mul_cancel₀ _ (zpow_ne_zero _ he)).symm
  have F : ∀ q ∈ zClosureOver qbar {P}, q.val.det = c * tau e q ^ z := by
    intro q hq
    let g := P⁻¹ * q
    have hg : g ∈ (X.sum t).mt RI.hod := by
      rw [show P = (X.sum t).P from rfl, hc.generic_qbar] at hq
      exact hq
    have htau : tau e (P * g) = tau e P * tau e g := tau_glSum_mul _ _
    rw [← show P * g = q from mul_inv_cancel_left ..,
      Units.val_mul, det_mul, hz g hg, hcP, htau, mul_zpow, mul_assoc]
  have cq : IsRationalPoint qbar c := by
    intro σ hσ
    have h₁ := F (twist σ P) (definedOver_zClosureOver σ hσ
      (subset_zClosureOver (Set.mem_singleton _)))
    apply mul_right_cancel₀ (zpow_ne_zero z ((map_ne_zero_iff σ σ.injective).mpr he))
    calc
      _ = σ (c * tau e P ^ z) := by rw [map_mul, map_zpow₀]; rfl
      _ = (twist σ P).val.det := by rw [← hcP]; exact σ.map_det _
      _ = _ := h₁
  obtain ⟨a,ha⟩ := isRationalPoint_iff.mp cq
  refine ⟨z,a,?_,?_⟩
  · rw [show (a : ℂ) = c from ha]
    exact div_ne_zero P.det.ne_zero (zpow_ne_zero _ he)
  · rw [show (a : ℂ) = c from ha]
    exact F

lemma det_period (X : Sys K n) {t : Sys K Unit}
    (ht : PositiveTate t RI.hod)
    (hm : (X.sum t).IsMHS RI.hod)
    (hc : (X.sum t).TorsorComparison) :
    ∃ z : ℤ, X.P.val.det / t.P.val.det ^ z ∈ qbar := by
  obtain ⟨z,c,_,h⟩ := exists_det_formula X ht hm hc
  have hne : t.P.val.det ≠ 0 := t.P.det.ne_zero
  refine ⟨z-1, ?_⟩
  have hP := h _ (subset_zClosureOver (Set.mem_singleton _))
  rw [RSys.sum_P, tau_glSum, glSum_val, det_fromBlocks_zero₂₁] at hP
  rw [zpow_sub₀ hne, zpow_one, div_div_eq_mul_div, hP, mul_div_cancel_right₀ _
    (zpow_ne_zero _ hne)]
  exact c.property

end MumfordTate.Round

end OAI.NumberTheory.Transcendence
