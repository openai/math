module

public import OAI.NumberTheory.Langlands.SessionFrame
import OAI.ArithmeticGeometry.Langlands.PairStairClosure
import OAI.NumberTheory.Langlands.Panel.EvalClosure
import OAI.NumberTheory.Langlands.Panel.Session.SessionClosure
import OAI.NumberTheory.Langlands.SessionLimit
import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.ScoreCAT

/-! Closure: macroscopic frame support from the finite staircase bound. -/

namespace OAI.NumberTheory.Langlands.Panel.Session

open ArithmeticGeometry.Langlands Geometry.Langlands
open _root_.Filter Topology

attribute [local instance] api pairStair evalAPI

private theorem total {Ω X : Type} [Finite Ω] [Nonempty Ω]
    (s : Stripe Ω X) (d : StairSide) {N : ℝ} (h : 1 ≤ N)
    {Y : Type*} [MetricSpace Y] [Zero Y] [CAT0Cone Y] (B : Book Ω Y) :
    coneAdd (dilate (N-1) (B (d.start s).point)) (B (d.finish s).point) =
      B (d.total N s.base s.full) := by
  have hn := sub_nonneg.mpr h
  have hs := Reading.joined s.base_le_full
  rw [← B.map_scale _ hn]
  cases d
  · exact ((hs.scale_left hn).map_add B).symm
  · rw [coneAdd_comm]
    exact ((hs.scale_right hn).map_add B).symm

public theorem frameAPI : FrameAPI := by
  constructor
  intro τ U Ω _ _ K _ _ _ S d ι _ n k κ _ δ _ s L r hk hs hL hr x J hx hJ
  rcases isEmpty_or_nonempty ι with h | h
  · have he : (fun i => (d.finish (s i)).point) = (fun i => (d.start (s i)).point) := by
      funext i
      have he : (s i).full = (s i).base := by
        ext
        rw [Stripe.full_same]
        exact and_iff_left (Subsingleton.elim ..)
      cases d <;> simp [StairSide.start, StairSide.finish, he]
    rw [he] at hJ
    have : J = 0 := by rw [← dist_eq_zero, ← dist_coneAdd_left _ J, hJ, dist_self]
    intro z
    simp [this]
  have hb : S.Mild (fun i => (s i).base.point) := by
    refine hs.mono (.of_forall fun i => ?_)
    simpa only [Reading.energy_point] using Partn.mass_mono (s i).base_le_full
  have hA : S.Mild (fun i => (d.start (s i)).point) := by cases d; exact hb; exact hs
  have hB : S.Mild (fun i => (d.finish (s i)).point) := by cases d; exact hs; exact hb
  let R j i (a : δ j i) := ((s i).along d (Word.redVec (n i) (r j i a))).point
  have hc (j) : S.Calm (R j) := by
    refine hs.calm.mono (.of_forall fun i a => ?_)
    simp only [R, Reading.energy_point]
    exact Partn.mass_mono ((s i).along_le_full ..)
  apply frameSupport_of_stair hJ
  simp only [hx]
  refine S.cuts.induction_rep (by apply isClosed_le <;> fun_prop) ?_
  intro z Z hz
  have ll := tendsto_finsetSum Finset.univ fun j _ =>
    (S.spec.rep_eval (hL j) (hc j)).cut_pair hz
  have rr := (((S.spec.rep_book hA).cut_dilate (Fintype.card ι - 1)).cut_add
    (S.spec.rep_book hB)).cut_pair hz
  obtain ⟨B,hamp⟩ := hs
  let l := (𝓝[>] (0:ℝ)) ×ˢ U.f
  have hsnd : Tendsto Prod.snd l U.f := tendsto_snd
  have hfst : Tendsto Prod.fst l (𝓝 (0:ℝ)) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have ht := (rr.comp hsnd).add ((tendsto_stairError K (Fintype.card ι)
    (hk.comp hsnd) (by simpa using hfst.mul_const B)).mul (hz.cut_norm.comp hsnd))
  rw [zero_mul, add_zero] at ht
  apply le_of_tendsto_of_tendsto_of_frequently (ll.comp hsnd) ht
  refine Frequently.of_curry (Eventually.frequently ?_)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with η hη
  apply Eventually.frequently
  filter_upwards [eventually_all.mpr (fun j => (hL j).fine (pow_pos hη.1 2)
    (pow_le_one₀ hη.1.le hη.2)), hr, hamp] with i hm hi ha
  obtain ⟨f,hf,hclose⟩ := hi
  simp only [Function.comp_apply]
  rw [total _ _ (by exact_mod_cast Fintype.card_pos (α := ι))]
  exact PairStair.const (S.P i) d (s i) (fun j => r j i) hη.1 hm ha hf hclose (z i)

end OAI.NumberTheory.Langlands.Panel.Session
