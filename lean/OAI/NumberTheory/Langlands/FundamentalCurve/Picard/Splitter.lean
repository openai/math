module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Lens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLoss
public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Read
public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.BoundTag
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PhaseTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SectorOf.PartOutEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon
import OAI.Analysis.Langlands.Pontryagin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-!
# Split oracle assembly

In particular supply the window-specialization input to sensor matching
and detection; use the jet phase theorem to see the given level motion
in these windows.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard
open ArithmeticIntersections Arith Sensors _root_.MeasureTheory
open scoped Ac

variable (B : Base)
  [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [B.R.GroupingSpec]
  [B.R.IsDense] [B.R.Complete] [HaveCanSpec]

private lemma sector {F : GField} (f : Family B F) (p : Nat.Primes)
    (w : FinPlace F) (hp : w.p = p) (d : ℝ) (X Y : f.register.Cut) :
    (∫ e in cell B F p w, ray f.register e d X Y ∂(B.prime p).law) =
      w.toPlace.weight * f.dir w d X Y := by
  let u := B.prime p
  let v := B.place F (.finite w)
  have s : v.SectorOf u := B.subsector_prime hp
  have ce : cell B F p w = {e : u.Eval | e.Picks v} := Set.ext fun _ => B.sector_eq_iff
  rw [ce, s.eval.restrict_law, integral_smul_measure, integral_map,
    show u.weight = 1 from B.weight_prime _, div_one,
    ENNReal.toReal_ofReal v.weight_pos.le, smul_eq_mul,
    show v.weight = w.toPlace.weight from Base.Regular.weight _ _]
  case hφ => exact s.eval.continuous_expand.measurable.aemeasurable
  case hfm => exact (ray_cont ..).aestronglyMeasurable
  congr 1
  let x := v.canSpec.sp (-d) 0 f.register X
  let y := v.canSpec.sp (-d) 0 f.register Y
  have step (e : v.Eval) :
      ray f.register (e.expand u) d X Y = e.gap x y := by
    unfold ray x y
    rw [(e.expand u).gap_eq (u.isLocal_reduce ..), e.gap_eq (v.isLocal_reduce ..),
      ← s.canSpec _ _ _ X, ← s.canSpec _ _ _ Y, ← Mor.push_sup,
      s.len_expand_partOut, s.len_expand_partOut]
  have it (U) : Integrable (fun e : v.Eval => e.len U) v.law :=
    (Arith.Place.Eval.continuous_len ..).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [step, Arith.Place.Eval.gap]
  have hl := v.isLocal_reduce (-d) 0 f.register.obj
  rw [integral_sub (it _) (it _), v.integral_len (hl.of_monic x.incl_monic),
    v.integral_len (hl.of_monic (x ⊓ y).incl_monic)]
  have h : width (-d) 0 = width 0 d := by simp [width]
  rw [← v.len_translate h x, ← v.len_translate h (x ⊓ y), map_inf,
    v.canSpec.translate_sp h f.register X, v.canSpec.translate_sp h f.register Y]
  rfl

public theorem lens [EvalRank] [B.R.Excess] : Lens B where
  nonneg A e d X Y := e.gap_nonneg (Arith.Place.isLocal_reduce ..) _ _
  triangle A e d X Y Z := e.gap_triangle (Arith.Place.isLocal_reduce ..) _ _ _
  short {p} A e {d t} X Y hd ht := by
    have s := (B.prime p).canSpec.slide_suffix_push_sp (neg_le_neg ht)
      (neg_nonpos.mpr hd.le) A
    unfold ray
    rw [← s X, ← s Y]
    exact e.gap_push (Arith.Place.isLocal_reduce ..) (Arith.Place.isLocal_reduce ..) _ _ _
  le {p} A e {d} X Y hd := by
    have w : width (-d) 0 = d := by simp [width,hd.le]
    rw [show dist X Y = gap X Y + gap Y X from rfl, mul_add]
    unfold rays ray
    have h := e.sp_eval_gap_le (B.prime p).canSpec (-d) 0 A
    rw [w] at h
    exact add_le_add (h X Y) (h Y X)
  sector {_} f p w hp {_} _ := sector B f p w hp _
  loss A p {d C X Y} h hd hx hy bx by' := by
    let v := B.prime p
    let s := v.canSpec
    let L (X Y : A.Cut) (e : v.Eval) := d * gap X Y - ray A e d X Y
    have it (X Y) : Integrable (L X Y) v.law :=
      (continuous_const.sub (ray_cont ..)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have eq (X Y) : (∫ e, L X Y e ∂v.law) = s.excess (-d) 0 A X Y := by
      have k := Arith.Place.Eval.integral_lossMap s (-d) 0 A A (aid _) X Y
      have w : width (-d) 0 = d := by simp [width,hd.le]
      simp only [Arith.Place.Eval.lossMap_aid, Arith.Place.Eval.lossPair, w,
        Specialization.excessMap_aid] at k
      exact k
    rw [show (fun e : v.Eval => d * dist X Y - rays A e d X Y) =
      fun e => L X Y e + L Y X e by
        funext e; dsimp only [L,rays]
        rw [show dist X Y = gap X Y + gap Y X from rfl]; ring,
      integral_add (it ..) (it ..), eq, eq,
      show s.excess (-d) 0 A Y X = s.excess (-d) 0 A X Y by
        unfold Specialization.excess; simp [inf_comm]]
    have k := sum_weight_mul_excess_le B.coprime_prime (fun p => (B.prime p).canSpec)
      {p} (fun _ => -d) (fun _ => 0) hx hy
    rw [Finset.sum_singleton, B.weight_prime, one_mul] at k
    linarith only [k, EReal.toReal_nonpos (h.nonpos (X ⊔ Y)), EReal.toReal_nonpos (h.nonpos (X ⊓ Y)), bx, by']

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open Analysis.Langlands CategoryTheory.Langlands
open _root_.Filter ArithmeticIntersections PNT Transverse
open scoped _root_.Topology

variable {B : Base} [B.Valid] [B.R.Ambient]
  (T : Tower B) [T.Valid]

omit [B.Valid] in
open TimeGroup in
private theorem ripple (phase : Jet.PhaseTheorem) : Ripple T := by
  intro q X x hx ε he
  obtain ⟨_,_,f,h⟩ := (Tower.Valid.level (T := T) q).exists_witness
  obtain ⟨c,hc,h⟩ := (phase f h).estimate X x hx ε he
  refine ⟨c,hc,?_⟩
  intro p hp e a d hd hw
  specialize h p hp e 1 a hd
  rw [one_mul,zpow_natCast] at h
  have hl : 1 ≤ scale (Jet.pitch p ((T.motion q).h p e) ^ a) := by
    rw [TimeGroup.scale, Real.one_le_exp_iff]
    change 0 ≤ Multiplicative.toAdd ((Multiplicative.ofAdd (logPrime p)) ^ a)
    rw [toAdd_pow]
    exact nsmul_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le) : 0 ≤ logPrime p) _
  dsimp only at h
  rw [scale_one, min_eq_left hl, mul_one, (T.motion q).D.eval_one hx] at h
  specialize h hw
  unfold Arith.Place.Eval.winDist Arith.Place.Eval.winGap at h
  rw [← add_div,div_le_iff₀ hd,mul_comm] at h
  exact h

variable [B.R.Grouping] [B.R.GroupingEval]
  [ArtinLevelAPI] [HeckePNT]

private theorem animate [CoreAPI] (r : Lens B) (F : GField) : Animate B F := by
  have hs := branch_horizon B F (by
    intro x y h
    by_contra! eq
    exact h ((pontryaginAPI.{0,0}.bidual_homeo _).injective (DFunLike.ext _ _ eq)))
    (ArtinLevelAPI.retained_cofinite B F)
  constructor
  · apply CoreAPI.action
    refine ⟨hs,?_⟩
    obtain ⟨_,_,_,l⟩ := (ArtinLevelAPI.level B F).exists_witness
    exact l.motion.places.mono (by rintro p ⟨e,h⟩; exact h.1)
  · intro f c C hC hf
    apply split_family r hf hC
    intro γ sel z l hl
    obtain ⟨K,k,hk⟩ := exists_compact_mem_nhds γ.time
    refine γ.tendsto_zero_of_integral (f := fun i => spark f (z i.1) l i.2) (branch_meas B F) sel k.bddAbove
      (γ.tendsto_time.eventually hk)
      (Eventually.of_forall fun n => spark_integrable f (z n) l _)
      (Eventually.of_forall fun n => Eventually.of_forall fun _ => r.spark_nonneg f (z n) l _) ?_
    exact (spark_fades r hf hC z hl k (hs.eventually_weight_le k)).mono_left γ.tendsto_atTop

public theorem splitter [KernelAPI] [OptimizationAPI] [HaveTapeSource]
    [LevelAPI] [TowerCompletionAPI] [WitnessAPI] [BaseStrongAPI] [BaseTailsAPI]
    [SplitLevelAPI] [LevelSplitAPI]
    [HaveStabCompat] [T.Restores] [LocalReciprocity]
    (r : Lens B) (phase : Jet.PhaseTheorem) (sensors : Sensors.Picard) :
    SplitOracle T.K := by
  intro F η un
  have h := animate r F
  obtain ⟨b,hb⟩ := rides_exists (boundTag T F) h.action (h.injective sensors) (by
    intro p e; rw [PrimeMotion.mem_sample_sel]; rfl)
  exact split_samples h hb r sensors (ripple T phase)
    (ArtinLevelAPI.level B F).retained_mem η un

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
