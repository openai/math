module

public import OAI.NumberTheory.ShaAV.MX.Eval.Kit
public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.MX.Path.Kit
import OAI.NumberTheory.ShaAV.MX.Eval.Local
import OAI.NumberTheory.ShaAV.MX.Eval.PacketBasic

/-!
# Proof of the evaluation kit

We start by fixing a slack `s` large enough for geometry and increment
costs. We work with probe arcs satisfying peak bounds of reciprocal
radius `s ^ 7`, arranging this for axis arcs by enlarging `s`. Exponents
are deliberately loose and only the dependence on level matters.

The bounds on coordinates for `inc` and the paths, and hence peak
bounds, are completely independent of the locations of centers. We
can form packet paths as sums and use the bounds through iterated
doubling. Altogether we may take the slack in the kit to be the
hundredth power of `s`.
-/

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC
open MvPowerSeries hiding X

variable [NNData]

private structure Start (X : AV) (s : Slack) : Prop where
  enough (w) : Enough X w (s w)
  inc (l w) : PeakBound w (s w ^ (l+7)) (X.param.inc l)

namespace Start

variable {X : AV} {s : Slack}

lemma mono (h : Start X s) {s' : Slack} (hle : s ≤ s') : Start X s' where
  enough w := (h.enough w).mono (hle w)
  inc l w := (h.inc l w).relax (pow_le_pow_left₀ (s.nonneg w) (hle w) _)

lemma exists_start [PathKit] [NNTheory] (X : AV) [X.Algebraic] :
    ∃ s, Start X s := by
  obtain ⟨F,_,hX⟩ := AV.Algebraic.exists_defined (X := X)
  obtain ⟨b,hb⟩ := enough_exists X
  obtain ⟨c,hc⟩ := X.param.gauss_inc hX (X.param_defined hX)
  let s := b ⊔ c
  have he (w) : Enough X w (s w) := (hb w).mono (le_max_left ..)
  refine ⟨s, he, fun l w => ?_⟩
  rw [show l+7 = (l+1)+6 by rfl, pow_add]
  apply PeakBound.of_coord _ (one_le_pow₀ (s.one_le w)) (he w)
  intro i
  have h : Control w (c w ^ (l+1)) ((X.param.inc l).coord i) (c w) := by
    simpa only [Control, inv_pow] using hc l w i
  have hle : c w ≤ s w := le_max_right ..
  exact (h.relax (pow_pos (c.pos w) _) (pow_le_pow_left₀ (c.nonneg w) hle _)).mono hle

lemma enlarge (h : Start X s)
    {I : Type} [Finite I] (t : I → X.Arc Unit)
    {K : OAI.NumberTheory.ShaFiniteness.Amb} (ht : ∀ a, (t a).Adm K) :
    ∃ s' : Slack, s ≤ s' ∧ Start X s' ∧ ∀ a w, PeakBound w (s' w ^ 7) (t a) := by
  obtain ⟨c,hc⟩ := Adm.uniform (fun ai : I × X.ι => (ht ai.1).coord ai.2)
  let s' := s ⊔ c
  have h' : Start X s' := h.mono le_sup_left
  refine ⟨s', le_sup_left, h', fun a w => ?_⟩
  rw [show s' w ^ 7 = s' w * s' w ^ 6 by rw [← pow_succ']]
  apply PeakBound.of_coord _ (s'.one_le w) (h'.enough w)
  intro i
  have hle : c w ≤ s' w := le_max_right ..
  exact (Control.relax (hc w (a,i)) (c.pos w) hle).mono hle

variable [MetricKit] [X.Standard] [X.Algebraic] {t : X.Arc Unit}

lemma path (h : Start X s) (l : ℕ) (x : X) (w)
    (ht : PeakBound w (s w ^ 7) t) :
    PeakBound w (s w ^ (l+63))
      (pathPoint X l (X.lift x + t)) := by
  have ht' := ht.relax (pow_le_pow_right₀ (s.one_le w) (Nat.le_add_left 7 l))
  have ha := (PeakBound.lift w x ht'.one).add ht' (h.enough w)
  have hb := (h.inc l w).relax
    (le_mul_of_one_le_right ht'.pos.le (one_le_pow₀ (n := 28) (s.one_le w)))
  rw [show l+63 = (l+7)+28+28 by rfl, pow_add, pow_add _ _ 28]
  exact (ha.rename _).add (hb.rename _) (h.enough w)

lemma bound (h : Start X s) (hz : t.base = 0)
    (ht : ∀ w, PeakBound w (s w ^ 7) t) :
    AtomBound X (s^100) t := by
  intro F b hp l m n x w D hb a d k
  let R := evalRate (s^100) l w D
  have hr : 0 < R := one_pos.trans_le (one_le_evalRate _ _ _ hb.one)
  have hc : Control w R
      (frameEval X b l (m+n) (pathPoint X l (X.lift x + t)) (atom X l m n a))
      (R ^ (4^l*m+n)) := by
    apply (h.path l x w (ht w)).frame_atom (h.enough w) hp
    · simpa [hz] using hb
    · rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hb.pos.le
      rw [Slack.pow_apply, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (s.one_le w) (by omega)
    · apply mul_le_mul_of_nonneg_right _ hb.pos.le
      rw [Slack.pow_apply, ← pow_mul]
      exact pow_le_pow_right₀ (s.one_le w) (by omega)
  have he : (k.sumElim d).degree = d.degree + k.degree := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, add_comm]
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    rfl
  rw [pathPacket, coeff_coeff_curry, add_assoc _ d.degree, ← he, pow_add]
  apply (div_le_iff₀ (pow_pos hr _)).mp
  rw [div_eq_mul_inv, ← inv_pow]
  exact hc.coeff_uniform (inv_pos.mpr hr) _

lemma props [PathKit] [NNTheory] (X : AV) [X.Standard] [X.Algebraic] :
    ∃ s, GrowthProps X s := by
  obtain ⟨s₀,h₀⟩ := exists_start X
  obtain ⟨F,_,hX⟩ := AV.Algebraic.exists_defined (X := X)
  obtain ⟨s,-,h,ha⟩ :=
    h₀.enlarge X.param.axis (X.param.adm_axis hX (X.param_defined hX))
  have ht {t : X.Arc Unit} (he : t = 0 ∨ ∃ a, t = X.param.axis a) :
      t.base = 0 ∧ ∀ w, PeakBound w (s w ^ 7) t := by
    rcases he with rfl | ⟨a,rfl⟩
    · exact ⟨rfl, fun w => PeakBound.zero w (one_le_pow₀ (s.one_le w))⟩
    · exact ⟨X.param.axis_base a, ha a⟩
  refine ⟨s^100, ?_, fun he => h.bound (ht he).1 (ht he).2, ?_, ?_, ?_⟩
  · exact fun w => (h.enough w).base.trans (le_self_pow₀ (s.one_le w) (by decide))
  · intro t K hz hadm
    obtain ⟨s',hle,h',ha'⟩ := h.enlarge (fun _ : Unit => t) (fun _ => hadm)
    exact ⟨s'^100, fun w => pow_le_pow_left₀ (s.nonneg w) (hle w) _,
      h'.bound hz (ha' ())⟩
  · intro l x w i hi j
    have hp : PeakBound w ((s^100 : Slack) w ^ (l+1)) (packetPoint X l x) := by
      refine ((PeakBound.lift w x (h.inc l w).one).add (h.inc l w) (h.enough w)).relax ?_
      rw [Slack.pow_apply, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (s.one_le w) (by omega)
    exact hp.bound (by simpa) j
  · intro l x w t he i hi j
    have hp : PeakBound w ((s^100 : Slack) w ^ (l+1))
        (pathPoint X l (X.lift x + t)) := by
      refine (h.path l x w ((ht he).2 w)).relax ?_
      rw [Slack.pow_apply, ← pow_mul]
      exact pow_le_pow_right₀ (s.one_le w) (by omega)
    exact hp.bound (by simpa [(ht he).1]) j

end Start

public theorem evalKit [NNTheory] [MetricKit] [PathKit] : EvalKit where
  growth X := Start.props X

end SAV.MX
