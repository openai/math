module

public import OAI.NumberTheory.Langlands.LocalGeneric
import OAI.NumberTheory.Langlands.AF.RecessTest
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.ULPlan.Fun

/-!
# The local generic fiber kit

This completes the category construction of Paper 1 calculus:generic.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac Topology
open MeasureTheory Filter
universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {A B : FB C}

section
variable [GenericSeed.{u}]

private theorem completeCuts (A : FB C) : CompleteSpace (Sb (gen C A)) := by
  refine Metric.complete_of_cauchySeq_tendsto fun S hS => ?_
  have lip d (X Y : Sb (gen C A)) :
      dist (genRed d X) (genRed d Y) ≤ max d 0 * dist X Y :=
    (genRedMono d A).rdist_le X Y
  have ex d : ∃ Q, Tendsto (fun n => genRed d (S n)) atTop (𝓝 Q) := by
    let r : NNReal := ⟨max d 0,le_max_right ..⟩
    have h : LipschitzWith r (fun X : Sb (gen C A) => genRed d X) := LipschitzWith.of_dist_le_mul (lip d)
    exact cauchySeq_tendsto_of_complete (h.uniformContinuous.comp_cauchySeq hS)
  choose Q hq using ex
  have sat : Saturated Q := by
    constructor
    · intro d e h
      exact tendsto_nhds_unique ((up A h).continuous_pull.continuousAt.tendsto.comp (hq e))
        ((hq d).congr fun n => (genRed_up (S n) h).symm)
    · intro d e h
      exact tendsto_nhds_unique ((down A h).continuous_push.continuousAt.tendsto.comp (hq e))
        ((hq d).congr fun n => (genRed_down (S n) h).symm)
  obtain ⟨X,hX⟩ := (genRedIso A).surjective ⟨Q,sat⟩
  have eq d : genRed d X = Q d := congrFun (congrArg Subtype.val hX) d
  refine ⟨X, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hS (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto (tendsto_rdist_genRed (S n) X) ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [eq, div_le_iff₀ hd, mul_comm]
  refine le_of_tendsto (tendsto_const_nhds.dist (hq d)) ?_
  filter_upwards [eventually_ge_atTop N] with m hm
  refine (lip d _ _).trans ?_
  rw [max_eq_left hd.le]
  exact mul_le_mul_of_nonneg_left (hN n hn m hm).le hd.le

variable [LocalCore C]

private theorem ae_bound (f : Mor A B) (Z : FB C)
    (m : (len (FG C)).rk ((gen C).map f) = len (FG C) (gen C Z))
    (h : ∀ e d, (evlen e).rk ((win d).map f) ≤ evlen e (win d Z)) :
    (fun e => (evlen e).winTop f) =ᵐ[evalLaw C] (fun e => evlen e (win 1 Z)) := by
  have mono (e : Eval C) d : (evlen e).wr f d ≤ (evlen e).winTop f :=
    ge_of_tendsto ((evlen e).tendsto_winTop _) ((eventually_ge_atTop d).mono fun _ x =>
      (evlen e).mono_wr _ x)
  have upper (e : Eval C) : (evlen e).winTop f ≤ evlen e (win 1 Z) := by
    refine le_of_tendsto ((evlen e).tendsto_winTop _) ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [div_le_iff₀ hd,mul_comm]
    simpa only [Length.win_eq _ Z d,max_eq_left hd.le] using h e d
  have ii d : Integrable (fun e => (evlen e).wr f d) (evalLaw C) :=
    (integrable_evlen _).div_const d
  have a := integrable_evlen (win 1 Z)
  have b : Integrable (fun e => (evlen e).winTop f) (evalLaw C) := by
    refine a.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun d => (ii d).1)
      (.of_forall fun e => (evlen e).tendsto_winTop _)) (.of_forall fun e => ?_)
    rw [Real.norm_of_nonneg (((evlen e).wr_nonneg _ _).trans (mono e 1))]
    exact upper e
  refine (integral_eq_iff_of_ae_le b a (.of_forall upper)).mp
    ((integral_mono b a upper).antisymm ?_)
  rw [integral_evlen,← len_gen,← m]
  refine le_of_tendsto (tendsto_gen_rank f) (.of_forall fun d => ?_)
  have hm := integral_mono (ii d) b (fun e => mono e d)
  unfold Length.wr Length.rk Length.sb at hm
  rw [integral_div,integral_evlen] at hm
  exact hm

private theorem denom (e : Eval C) (f : Mor A B) (h : ((gen C).map f).IsIso) :
    evlen e (win 1 A) = evlen e (win 1 B) :=
  congrFun (Measure.eq_of_ae_eq
    ((ae_bound f A ((len _).rk_monic h.monic) fun _ _ => (evlen _).rk_le_src _).symm.trans
      (ae_bound f B ((len _).rk_epic h.epic) fun _ _ => (evlen _).rk_le_tgt _))
    (continuous_evlen _) (continuous_evlen _)) e

private theorem iso (e : Eval C) (f : IsoA (gen C A) (gen C B)) :
    evlen e (win 1 A) = evlen e (win 1 B) := by
  obtain ⟨_,s,t,h,k⟩ := gen_roof f.hom
  exact (denom e s h).symm.trans (denom e t (k ▸ h.seq ⟨_,f.hom_inv,f.inv_hom⟩))

public theorem evlen_win_one_iso (e : Eval C) (f : IsoA (gen C A) (gen C B)) :
    evlen e (win 1 A) = evlen e (win 1 B) := iso e f

private def ev (e : Eval C) : Length (FG C) ℝ where
  toFun X := evlen e (win 1 (FG.rep X))
  zero := (evlen e).zero
  nonneg _ := (evlen _).nonneg _
  add := by
    intro X Y Z _ _ s
    obtain ⟨_,_,_,_,i,j,k,_⟩ := gen_lift_short (B := FG.rep Y) s
    rw [← iso e (B := FG.rep X) i,← iso e (B := FG.rep Z) j]
    exact (evlen e).add (k 1)

private def evalData : GenericEvalData C where
  ev := ev
  len_obj _ _ := rfl
  tends {A B} f := by
    obtain ⟨Z,_,i,_,s,k⟩ := gen_lift_cut ((gen C).map f).range
    have m (ℓ : Length (FG C) ℝ) : ℓ.rk ((gen C).map f) = ℓ (gen C Z) := by
      rw [Length.rk,← k]
      exact ℓ.rk_monic s.gen.monic
    have hh d : ((win d).map f).range ≤ ((win d).map i).range := by
      rw [← genRed_range s.mono]
      exact (range_le_genRed_iff _ _).mpr k.ge d
    have hi := ae_bound f Z (m _) (fun e d =>
      ((evlen e).sb_mono (hh d)).trans_eq ((evlen e).rk_monic (s d).monic))
    filter_upwards [hi] with e he
    rw [m]
    change Tendsto _ _ (𝓝 (evlen e (win 1 Z)))
    rw [← he]
    exact (evlen e).tendsto_winTop f

end

variable [Serre.Available.{u}]

private theorem seed : Nonempty (GenericSeedData C) := by
  let U : UFrame ℝ := ⟨Ultrafilter.of atTop⟩
  have k : U.f ≤ atTop := Ultrafilter.of_le _
  let L (d : ℝ) : Length C ℝ := {
    toFun X := len C X / max d 1
    zero := by rw [Length.zero,zero_div]
    add h := by rw [(len C).add h,add_div]
    nonneg X := div_nonneg ((len C).nonneg _) (zero_le_one.trans (le_max_right ..)) }
  let P := U.bounded (fun d => (L d).en)
  have ok (A : FB C) : P.ok (fun d => win d A) := by
    refine ⟨ENNReal.ofReal (len C (win 1 A)),ENNReal.ofReal_ne_top,?_⟩
    filter_upwards [k (eventually_ge_atTop 1)] with d hd
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := zero_lt_one.trans_le hd
    show len C (win d A) / max d 1 ≤ _
    rw [max_eq_left hd,(len C).win_eq A d,max_eq_left h0.le,mul_div_cancel_left₀ _ h0.ne']
  let F := P.into win ok
  have t := P.transfers_real L (fun _ => rfl)
  have h : F.RecessTest := by
    intro A B f
    refine tendsto_nhds_unique (t.rk (F A) (F B) (fun d => (win d).map f)) ?_
    refine (((len C).tendsto_winTop f).mono_left k).congr' ?_
    filter_upwards [k (eventually_ge_atTop 1)] with d hd
    show _ = (len C).rk ((win d).map f) / max d 1
    rw [max_eq_left hd]
  exact h.nonempty_seed

/-- The generic fiber category construction, via existence of Serre quotients. -/
public opaque GenericKit.proved : GenericKit.{u} :=
  letI : GenericSeed.{u} := { data := fun _ => Classical.choice seed }
  { complete _ := lengthComplete_iff.mpr fun X => completeCuts (FG.rep X)
    evals _ := evalData }

end OAI.NumberTheory.Langlands
