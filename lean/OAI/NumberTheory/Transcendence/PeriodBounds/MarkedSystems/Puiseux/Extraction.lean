module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Sector
public import OAI.NumberTheory.Transcendence.AffineSol
public import Mathlib.RingTheory.Etale.Basic
import OAI.NumberTheory.Transcendence.Curves.Cover.Tame
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHPV

/-!
# Extracting Puiseux expansions from analytic lifts
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open LaurentSeries

variable {A B : Type} [CommRing A] [CommRing B] {f : A →+* ℂ⸨X⸩} {r : ℝ}

@[expose] public section

/-- Summation of a converging arc at a nonzero point of the disk. -/
def Ready.eval (h : Ready f r) (w : punctured r) : A →+* ℂ where
  toFun a := (f a).sumAt w
  map_zero' := by rw [map_zero]; exact HasSumAt.zero.sumAt
  map_add' a b := by rw [map_add]; exact ((h a w.2.1 w.2.2).add (h b w.2.1 w.2.2)).sumAt
  map_one' := by rw [map_one]; exact HasSumAt.one.sumAt
  map_mul' a b := by rw [map_mul]; exact ((h a w.2.1 w.2.2).mul (h b w.2.1 w.2.2) w.2.1).sumAt

lemma Ready.sum_eval (h : Ready f r) (w : punctured r) (a : A) :
    HasSumAt (f a) w (h.eval w a) := h a w.2.1 w.2.2

lemma Ready.continuous_eval (h : Ready f r) (a : A) :
    Continuous (fun w => h.eval w a) :=
  (h a).analyticOnNhd.continuousOn.domRestrict

lemma Ready.reports (s : Setting A) (h : Ready s.float r) (hz : ‖q s.z‖ < r) :
    s.Reports (h.eval ⟨q s.z, q_ne _, hz⟩) := ⟨h.sum_eval _, r, hz, h⟩

/-- Summation at the sector parameter with denominator e. -/
def Emits (s : Setting A) (e : ℕ+) (g : B →+* ℂ⸨X⸩) (u : B →+* ℂ) : Prop :=
  ∀ b, HasSumAt (g b) (q (s.z / (e : ℕ))) (u b)

lemma Emits.unique {s : Setting A} {e g} {u v : B →+* ℂ} (h : Emits s e g u)
    (k : Emits s e g v) : u = v := RingHom.ext fun b => (h b).unique (k b)

end

private abbrev Spot (A : Type) [CommRing A] := Sol (algebraMap ℤ ℂ) A

private def spot (x : A →+* ℂ) : Spot A :=
  ⟨x, DFunLike.congr_fun (Subsingleton.elim (x.comp (algebraMap ℤ A)) _)⟩

variable [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]

open Filter Analytic OAI.NumberTheory.Transcendence.MumfordTate.M.RH

-- Adapted from Curves.Cover.Tame, Beam.extracted.
private lemma extract (hr : 0 < r)
    (d : ℂ → Spot B) (cd : ContinuousOn d (punctured r))
    (h : ∀ a, Represents (f a) r (fun w => (d w).restrict A a)) :
    ∃ g : B →+* ℂ⸨X⸩, (∀ a, g (algebraMap A B a) = f a) ∧
      ∀ b, Represents (g b) r (fun w => d w b) := by
  have hol w (hw : w ∈ punctured r) : HolAt d w := by
    apply ((Sol.holIsoAt_restrict A (d w)).holImmersionAt.regAt_comp_iff
      (cd.continuousAt (isOpen_punctured.mem_nhds hw))).mp
    exact Sol.regAt_iff.mpr <| mem_of_superset (isOpen_punctured.mem_nhds hw)
      (fun z hz a => holAt_iff.mpr ((h a).analyticOnNhd z hz))
  have ex (b : B) : ∃ f, Represents f r (fun w => d w b) := by
    have diff : DifferentiableOn ℂ (fun w => d w b) (punctured r) :=
      fun w hw => ((Sol.regAt_apply _ b).comp (hol _ hw)).analyticAt.differentiableAt.differentiableWithinAt
    obtain ⟨s,hs⟩ := Sol.norm_le_restrict (algebraMap ℤ ℂ)
      (Algebra.IsIntegral.isIntegral (R := A) b)
    have m : Moderate (fun w => (∑ a ∈ s, ‖(d w).restrict A a‖) + 1) 0 :=
      Moderate.add (Moderate.sum fun a _ =>
        (Moderate.of_meromorphicAt ((h a).atZero hr).meromorphicAt).norm) (.const _)
    have : Moderate (fun w => d w b) 0 :=
      m.of_isBigO (.of_bound 1 (.of_forall fun w => by
        rw [one_mul]
        exact (hs (d w)).trans (le_abs_self _)))
    obtain ⟨n,m⟩ := this
    obtain ⟨C,bound⟩ := m.bound
    apply exists_represents_of_moderate hr diff n C
    filter_upwards [self_mem_nhdsWithin, bound] with w hw h
    rw [sub_zero, norm_pow, norm_inv, inv_pow, ← div_eq_mul_inv] at h
    rw [mul_comm]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr (show w ≠ 0 from hw)) _)).mp h
  choose g hg using ex
  refine ⟨⟨⟨⟨g, ?_⟩, ?_⟩, ?_, ?_⟩, fun a => (hg _).unique (h a) hr, hg⟩
  · exact (hg _).unique (.congr .one (fun _ _ => (map_one _).symm)) hr
  · exact fun a b => (hg _).unique (((hg a).mul (hg b)).congr
      (fun _ _ => (map_mul _ _ _).symm)) hr
  · exact (hg _).unique (.congr .zero (fun _ _ => (map_zero _).symm)) hr
  · exact fun a b => (hg _).unique (((hg a).add (hg b)).congr
      (fun _ _ => (map_add _ _ _).symm)) hr

/-- Every solution has a Puiseux representative converging
on the corresponding root disk. One denominator suffices. -/
public lemma exists_branch_disk {s : Setting A} {x : A →+* ℂ} (hx : s.Reports x)
    (h : Ready s.float r) (hz : ‖q s.z‖ < r) :
    ∃ e : ℕ+, ∀ u : Sol x B,
      ∃ g : B →+* ℂ⸨X⸩, Branch s e g ∧ Emits s e g u.toRingHom ∧ Ready g (rootRad r e) := by
  have hr := lt_of_le_of_lt (norm_nonneg _) hz
  let y : C(punctured r, Spot A) :=
    ⟨fun w => spot (h.eval w), (Sol.continuous_iff _).mpr h.continuous_eval⟩
  obtain ⟨e, lift⟩ := lifts_after_pow (Sol.isCoveringMap_restrict A) (Sol.finite_restrictFiber B)
    hr y
  let z₀ : punctured (rootRad r e) := ⟨_, punctured_q_div e hz⟩
  have z₀e : radPow hr e z₀ = ⟨q s.z, q_ne _, hz⟩ := Subtype.ext (q_div_pow ..)
  refine ⟨e, fun u => ?_⟩
  have proj : (spot u.toRingHom).restrict A = y (radPow hr e z₀) := by
    rw [z₀e]
    exact Sol.ext fun a => (u.commutes a).trans (DFunLike.congr_fun
      (hx.unique (h.reports s hz)) a)
  obtain ⟨D, Dx, Dp⟩ := lift _ _ proj

  -- As in Beam.reached.
  let d := Function.extend Subtype.val D (fun _ => spot u.toRingHom)
  have de (w : punctured (rootRad r e)) : d w = D w := Subtype.val_injective.extend_apply _ _ _
  have dd : ContinuousOn d (punctured (rootRad r e)) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (D.continuous.congr fun w => (de w).symm)

  have rep (a : A) : Represents (expand e (s.float a)) (rootRad r e)
      (fun w => (d w).restrict A a) := by
    intro w hw hi
    let t : punctured (rootRad r e) := ⟨w, hw, hi⟩
    change HasSumAt _ _ ((d t).restrict A a)
    rw [hasSumAt_expand, de t, Dp]
    exact h.sum_eval (radPow hr e t) _

  obtain ⟨g, hg, repg⟩ := extract (f := (expand e).toRingHom.comp s.float)
    (rootRad_pos hr e) d dd rep
  refine ⟨g, hg, fun b => ?_, fun b => (repg b).canonical⟩
  have hh := repg b z₀.2.1 z₀.2.2
  dsimp only at hh
  rw [de, Dx] at hh
  exact hh

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
