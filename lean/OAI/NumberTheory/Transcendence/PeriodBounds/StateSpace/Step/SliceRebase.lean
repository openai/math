module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Rebase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.SliceBalanced
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Lift
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.ProductStates

/-!
# Central shift

Same method as pad reindex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace RebaseAux

open AmbientSpace

lemma add_l (t t' : Therm) : t.l + (t'.l - t.l) = t'.l := by ring
lemma add_u {t t' : Therm} (h : t.width = t'.width) : t.u + (t'.l - t.l) = t'.u := by
  unfold Therm.width at h; linarith

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]
section
variable {t' : Therm}

omit [Finite ι] in
lemma splice_shift {B L H : DigitBand ι} (p : B.Parts L H) (x : A (Labels L)) (y : A (Labels H)) (s : ℝ) :
    A.shift (p.splice x y) s = p.splice (A.shift x s) (A.shift y s) := by
  simp only [DigitBand.Parts.splice, ← Arena.run_shift, Arena.shift_pack]

lemma step_shift (h : t.width = t'.width) (B : DigitBand ι) :
    A.shift (B.step A t 0) (t'.l - t.l) = B.step A t' 0 := by
  simp only [DigitBand.step, DigitBand.steps, splice_shift, Arena.shift_anchor, add_l, add_u h]

def rise (t' : Therm) (x : AmbientSpace A t ι) : AmbientSpace A t' ι :=
  form t' fun n => A.shift (x.rep n) (t'.l - t.l)

variable (h : t.width = t'.width)
include h

lemma holds_rise {x : AmbientSpace A t ι} {f : Series A ι} (hx : Holds f x) :
    Holds (fun n => A.shift (f n) (t'.l - t.l)) (rise t' x) := by
  refine (holds_form ?_).congr_dist ?_
  · obtain ⟨M,p⟩ := (holds_rep x).near
    refine ⟨M,p.mono fun n b => ?_⟩
    beta_reduce
    rw [zeroSeries, ← step_shift h, Arena.dist_shift_shift]
    exact b
  · simpa only [Arena.dist_shift_shift] using! (holds_rep x).zero hx

lemma iso : Isometry (rise t' : AmbientSpace A t ι → _) :=
  Isometry.of_dist_eq fun x y => tendsto_nhds_unique
    ((holds_rise h (holds_rep x)).dist (holds_rise h (holds_rep y))) (by
      simpa only [Arena.dist_shift_shift] using! (holds_rep x).dist (holds_rep y))

lemma wave : WMap (rise t' : AmbientSpace A t ι → _) :=
  UL.wMap (fun _ => A.wMap_shift _) (iso h).continuous fun _ _ g => holds_rise h g

variable [AmbientFacts] [A.FlagInterpolation] [A.Fold]

lemma stage {B : DigitBand ι} (x : A (Labels B)) :
    embed t' (A.shift x (t'.l - t.l)) = rise t' (embed t x) := by
  refine (holds_rho (embed_lives _)).unique
    ((holds_rise h (holds_rho (embed_lives x))).congr ?_)
  filter_upwards [B.eventually_radial.filter_mono filt_le] with n hn
  simp only [AmbientSpace.rho, restrict_ge_embed hn, DigitBand.grow, splice_shift, Arena.shift_anchor, add_l, add_u h]

lemma tall [Arena.Facts] {x : AmbientSpace A t ι} {a S} (hx : x.Close a S) :
    (rise t' x).Close a S := by
  intro n hn
  obtain ⟨y,c,d⟩ := hx n hn
  refine ⟨_, ?_, by rw [stage h, (iso h).dist_eq]; exact d⟩
  simpa only [add_l, add_u h] using c.shift (t'.l - t.l)

end

variable [AmbientFacts] [A.FlagInterpolation] [A.Fold] [Arena.Facts] [CoreFacts]

lemma val_rebase {t' : Therm} (h : t.width = t'.width) (x : StateSpace A t ι) :
    (x.rebase t').val = rise t' x.val :=
  val_map ((iso h).continuous.comp isometry_val.continuous)
    (fun _ ⟨_,p⟩ => ⟨_,tall h p⟩) x

lemma isometry_rebase {t' : Therm} (h : t.width = t'.width) :
    Isometry (rebase t' : StateSpace A t ι → _) := by
  exact Isometry.of_dist_eq fun x y => by
    rw [← dist_val, val_rebase h, val_rebase h, (iso h).dist_eq, dist_val]

lemma wMap_rebase {t' : Therm} (h : t.width = t'.width) :
    WMap (rebase t' : StateSpace A t ι → _) := by
  apply wMap_of_val
  rw [show val ∘ (rebase t' : StateSpace A t ι → _) = rise t' ∘ val from funext (val_rebase h)]
  exact (wave h).comp wMap_val

lemma close_rebase {t' : Therm} (h : t.width = t'.width) {x : StateSpace A t ι}
      {a : Bond} {S : ℝ} (hx : x.Close a S) :
    (x.rebase t').Close a S := by
  rw [Close, val_rebase h]; exact tall h hx

lemma localized_rebase {t' : Therm} (h : t.width = t'.width) {x : StateSpace A t ι} (hx : x.Localized) :
    (x.rebase t').Localized := by
  exact hx.imp fun _ => close_rebase h

lemma restrict_rebase {t' : Therm} (h : t.width = t'.width) (B : DigitBand ι) (x : StateSpace A t ι) :
    (x.rebase t').restrict B = A.shift (x.restrict B) (t'.l - t.l) := by
  have q : Tendsto (fun n => embed t' (A.shift (x.rho n) (t'.l - t.l))) atTop
      (𝓝 (x.rebase t').val) := by
    simp only [stage h, val_rebase h]
    exact ((iso h).continuous.tendsto _).comp (StateSpace.tendsto_rho x)
  refine tendsto_nhds_unique
    (restrict_lim B (lives _) q (.of_forall fun _ => embed_lives _)) ?_
  refine (((A.isometry_shift _).continuous.tendsto _).comp
    (restrict_lim B (lives x) (StateSpace.tendsto_rho x) (.of_forall fun _ => embed_lives _))).congr' ?_
  filter_upwards [B.eventually_radial] with n hn
  simp only [Function.comp_apply, restrict_le_embed hn, DigitBand.crop, Arena.gradeK_shift, Arena.gradeQ_shift]

lemma length_rebase {t' : Therm} (h : t.width = t'.width) (x : StateSpace A t ι) :
    (x.rebase t').length = x.length := by
  rw [length, length, AmbientSpace.length, AmbientSpace.length]
  refine congrArg (limUnder atTop) (funext fun n => ?_)
  change (radial n).len t' ((x.rebase t').restrict _) = (radial n).len t (x.restrict _)
  rw [restrict_rebase h, DigitBand.len, ← step_shift h, Arena.length_shift, Arena.length_shift,
    add_sub_add_right_eq_sub, DigitBand.len]

lemma tails_rebase {t' : Therm} (h : t.width = t'.width) {x : StateSpace A t ι}
      {a : Bond} {s : Tail} {j : ℤ} (hx : x.Tails a s j) :
    (x.rebase t').Tails a s j := by
  intro B i hi
  rw [restrict_rebase h]
  specialize hx B i hi
  cases s <;> obtain ⟨y,d⟩ := hx <;> refine ⟨A.shift y (t'.l - t.l), ?_⟩ <;>
    simpa only [splice_shift, Arena.shift_anchor, add_l, add_u h] using
      ((A.dist_shift_shift _ _ (t'.l - t.l)).trans_le d)

variable [TensorFacts]

lemma rebase_self (x : StateSpace A t ι) : x.rebase t = x := by
  exact ext_restrict fun B => by rw [restrict_rebase rfl, sub_self, Arena.shift_zero]

lemma rebase_rebase {t' t'' : Therm} (h : t.width = t'.width) (h' : t'.width = t''.width)
      (x : StateSpace A t ι) :
    (x.rebase t').rebase t'' = x.rebase t'' := by
  exact ext_restrict fun B => by
    rw [restrict_rebase h', restrict_rebase h, restrict_rebase (h.trans h'), Arena.shift_shift]
    congr 1; ring

lemma rebase_tensor {t' : Therm} (h : t.width = t'.width) {κ : Type} [Finite κ]
      (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).rebase t' = (x.rebase t').tensor (y.rebase t') := by
  exact ext_restrict fun B => by
    simp only [restrict_rebase h, StateSpace.restrict_tensor, DigitBand.stitch,
      ← Arena.run_shift, Arena.shift_pack]

lemma rebase_reindex {t' : Therm} (h : t.width = t'.width) {κ : Type} [Finite κ]
      (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).rebase t' = (x.rebase t').reindex e := by
  exact ext_restrict fun B => by
    simp only [restrict_rebase h, StateSpace.restrict_reindex, Arena.run_shift]

lemma rebase_pile {t' : Therm} (h : t.width = t'.width) {κ : Type} [Finite κ]
      (x : κ → StateSpace A t ι) :
    (pile x).rebase t' = pile (fun i => (x i).rebase t') := by
  exact ext_restrict fun B => by
    simp only [restrict_rebase h, StateSpace.restrict_pile, DigitBand.pile,
      ← Arena.run_shift, Arena.shift_packPi]

variable [ActionFacts] [GradeFacts]

lemma rebase_act {ι : Type} [Fintype ι] [DecidableEq ι] {t' : Therm} (h : t.width = t'.width)
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x : StateSpace A t ι) :
    (x.act g).rebase t' = (x.rebase t').act g := by
  refine TurnAux.commute (rebase t') (isometry_rebase h).continuous (rebase_tensor h) ?_ ?_ hg x
  · intro c y
    have q (B : DigitBand (ι ⊕ ι)) :
        ((y.act (tickDiag c)).rebase t').restrict (B.shift c) =
          ((y.rebase t').act (tickDiag c)).restrict (B.shift c) := by
      simp only [tickDiag, restrict_rebase h, restrict_ticks, Arena.run_shift]
    exact ext_restrict fun B => by rw [← DigitBand.shift_neg c B]; exact q _
  · intro m hm y
    exact ext_rho fun n => by
      simp only [rho, radial, restrict_rebase h, restrict_int hm, Arena.run_shift]
      rfl

end RebaseAux

theorem RebaseLaw.of_prerequisites [AmbientSpace.AmbientFacts] [Arena.Facts] [CoreFacts]
    [TensorFacts] [ActionFacts] [GradeFacts] : RebaseLaw where
  restrict_rebase := RebaseAux.restrict_rebase
  rebase_self := RebaseAux.rebase_self
  rebase_rebase := RebaseAux.rebase_rebase
  isometry_rebase := RebaseAux.isometry_rebase
  wMap_rebase := RebaseAux.wMap_rebase
  length_rebase := RebaseAux.length_rebase
  close_rebase := RebaseAux.close_rebase
  localized_rebase := RebaseAux.localized_rebase
  tails_rebase := RebaseAux.tails_rebase
  rebase_tensor := RebaseAux.rebase_tensor
  rebase_reindex := RebaseAux.rebase_reindex
  rebase_pile := RebaseAux.rebase_pile
  rebase_act := RebaseAux.rebase_act

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
