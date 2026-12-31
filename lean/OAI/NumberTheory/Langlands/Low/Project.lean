module

public import OAI.NumberTheory.Langlands.LowOverlap
public import OAI.NumberTheory.Langlands.Transverse.Balance
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.Length.WinProfile

/-!
An exact transverse projection on the passive wires, tested on all cuts at all widths.
Balancedness follows from overlap, integrating products of profiles. Thus
projection gives the full allowable profile, by matching lower bound on total length.
-/

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac
open Depths Filter Topology MeasureTheory Set

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (F : TFun N (FB C)) {d : ℝ} (hd : 0 < d) {X Y : N}


private lemma sharp {a b : ℝ → ℝ} (ha : ∀ t, ContinuousWithinAt a (Ici t) t)
    (hb : ∀ t, ContinuousWithinAt b (Ici t) t)
    (ia : IntegrableOn a (Ioi 0)) (ib : IntegrableOn b (Ioi 0))
    (le : ∀ t, a t ≤ b t) (tot : ∫ t in Ioi 0, b t ≤ ∫ t in Ioi 0, a t)
    {t} (ht : 0 ≤ t) : a t = b t := by
  have ae := (integral_eq_iff_of_ae_le ia ib (Eventually.of_forall le)).mp
    ((integral_mono ia ib le).antisymm tot)
  by_contra h
  obtain ⟨s, hs, u⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    ((ha t).eventually_lt (hb t) ((le t).lt_of_ne h))
  have ae' := ae_restrict_of_ae_restrict_of_subset
    (show Ioo t s ⊆ Ioi 0 from fun _ e => ht.trans_lt e.1) ae
  have : NeZero (volume.restrict (Ioo t s)) := ⟨by simpa using (show t < s from hs)⟩
  obtain ⟨z, hz, e⟩ := ((ae_restrict_mem measurableSet_Ioo).and ae').exists
  exact (u ⟨hz.1.le, hz.2⟩).ne e

private theorem play :
    Transverse.Eval (rank F) (port F hd).ten ((eval F d).toAF.ppLength (len C)) :=
  ⟨(eval F d).toAF.ppLength_mono _, fun B _ p => by
    rw [← port_rank F hd]; exact (port F hd).sz p B⟩

public theorem profile_bound (p : Sb (win d (F X))) (t : ℝ) :
    (len C).profile p.obj t ≤ rank F X := by
  apply ((len C).profile_sub p t).trans
  rw [Length.profile_win]
  split
  · exact le_rfl
  · exact (len C).nonneg _

private theorem int_min {a : ℝ → ℝ} (ha : IntegrableOn a (Ioi 0)) (nn : ∀ t, 0 ≤ a t)
    {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun t => min (a t) y) (Ioi 0) :=
  Integrable.mono' ha (ha.aestronglyMeasurable.inf aestronglyMeasurable_const)
    (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (le_min (nn t) hy)]
      exact min_le_left ..)

variable [StarTensor C] [wt : WindowTensor C] [ab : Abel C.op]
include wt ab

private theorem balanced (p : Sb (win d (F X))) {y : ℝ} (hy : 0 ≤ y) :
    Transverse.Balanced (rank F) (port F hd).ten ((eval F d).toAF.ppLength (len C))
      (X := X) p y (len C p.obj - ∫ t in Ioi 0, min ((len C).profile p.obj t) y) := by
  intro B q
  let r := (port F hd).cyl X q ⊓ lcyl F hd B p
  change Sb (win d (F B)) at q
  change len C r.obj ≤ len C q.obj * _ + _ * _
  have kp := (killed_win ..).sub p
  have kq := (killed_win ..).sub q
  have kr := (killed_win ..).sub r
  have ip := (len C).integrableOn_profile kp
  have i1 := ((len C).integrableOn_profile kq).mul_const y
  have im := int_min ip ((len C).profile_nonneg _) hy
  have i2 := (Integrable.sub ip im).mul_const (rank F B)
  rw [← (len C).integral_profile_total kr, ← (len C).integral_profile_total kq,
    ← (len C).integral_profile_total kp, ← integral_sub ip im, ← integral_mul_const,
    ← integral_mul_const]
  apply le_trans _ (integral_add i1 i2).le
  apply integral_mono ((len C).integrableOn_profile kr) (i1.add i2)
  intro t
  apply le_of_eq_of_le (profile_overlap F hd q p t)
  exact (show ∀ a b r : ℝ, 0 ≤ a → a ≤ r →
      a*b ≤ a*y + (b - min b y)*r from by
    intro a b r ha hb
    have := mul_le_mul_of_nonneg_left (min_le_right b y) ha
    have := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (min_le_left b y))
    linarith) _ _ _ ((len C).profile_nonneg q.obj t) (profile_bound F q t)

omit wt ab [StarTensor C] in
private lemma push_le {A B : C} (p : Sb A) (f : Mor A B) (t : ℝ) :
    (len C).profile (f.push p).obj t ≤ (len C).profile p.obj t := by
  have h : f.push p = (p.incl ≫ₐ f).range := by rw [Mor.range_seq, Sb.range_incl]
  rw [h]
  exact (len C).profile_epic (Mor.factor_epic _) _

public theorem profile_project {Z : N} (hz : rank F Z = 1) {f : Mor (X ⊗ₒ Z) Y}
    (hf : Transverse.Projects (rank F) f (rank F Y) 0)
    (p : Sb (win d (F X))) (t : ℝ) :
    (len C).profile (((eval F d).map f).push ((port F hd).cyl Z p)).obj t =
      min ((len C).profile ((port F hd).cyl Z p).obj t) (rank F Y) := by
  let q := (port F hd).cyl Z p
  let r := ((eval F d).map f).push q
  have lb (t : ℝ) : (len C).profile q.obj t ≤ (len C).profile p.obj t := by
    have h := profile_overlap F hd p (⊤ : Sb (win d (F Z))) t
    have e : lcyl F hd X (⊤ : Sb (win d (F Z))) = ⊤ := (port F hd).ten.lcyl_top X
    rw [e, inf_top_eq] at h
    exact h.le.trans (mul_le_of_le_one_right ((len C).profile_nonneg ..)
      ((profile_bound F _ _).trans hz.le))
  have ub (t : ℝ) : (len C).profile r.obj t ≤
      min ((len C).profile q.obj t) (rank F Y) :=
    le_min (push_le ..) (profile_bound F _ _)
  have y : 0 ≤ rank F Y := (len C).nonneg _
  have x := hf.image (play F hd) (balanced F hd p y)
  rw [mul_zero, sub_zero, hz, mul_one] at x
  change len C p.obj - (len C p.obj - _) ≤ len C r.obj at x
  have k := (killed_win ..).sub r
  rw [sub_sub_cancel, ← (len C).integral_profile_total k] at x
  refine le_antisymm (ub t) ((min_le_min (lb t) le_rfl).trans ?_)
  rw [← (len C).profile_clamp p.obj t, ← (len C).profile_clamp r.obj t]
  exact (sharp ((len C).continuousWithinAt_profile _)
    (fun _ => ((len C).continuousWithinAt_profile _ _).min continuousWithinAt_const)
    ((len C).integrableOn_profile k)
    (int_min ((len C).integrableOn_profile ((killed_win ..).sub p))
      ((len C).profile_nonneg _) y)
    (fun t => (ub t).trans (min_le_min (lb t) le_rfl))
    x (le_max_right ..)).ge

end OAI.NumberTheory.Langlands.Low
