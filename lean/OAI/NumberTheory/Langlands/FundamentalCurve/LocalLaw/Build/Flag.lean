module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import OAI.NumberTheory.Langlands.ScoreRealize
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Window
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# A normalized window of flags over a volume lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter MeasureTheory

structure Ground where
  L : Type
  [lattice : CompleteLattice L]
  [ranked : Ranked L]
  [cut : CutOK L]
  positive : 0 < rk (⊤ : L)

attribute [instance] Ground.lattice Ground.ranked Ground.cut

def Ground.vol (A : Ground) := rk (⊤ : A.L)
theorem Ground.pos (A : Ground) : 0 < A.vol := A.positive

@[ext] structure Flag (A : Ground) where
  score : Score A.L
  bounded : score.Bounded

namespace Flag

variable {A : Ground} {x y : Flag A}

def cut (x : Flag A) (t : ℝ) : A.L := x.score.ge (-t)

theorem mono (x : Flag A) : Monotone x.cut :=
  fun _ _ h => x.score.ge_antitone (neg_le_neg h)

instance : PartialOrder (Flag A) :=
  PartialOrder.lift score (fun _ _ h => Flag.ext h)

instance : Lattice (Flag A) where
  sup x y := ⟨_, x.bounded.sup y.bounded⟩
  inf x y := ⟨_, x.bounded.inf y.bounded⟩
  le_sup_left x y := le_sup_left (a := x.score) (b := y.score)
  le_sup_right x y := le_sup_right (a := x.score) (b := y.score)
  sup_le x y z := sup_le (a := x.score) (b := y.score) (c := z.score)
  inf_le_left x y := inf_le_left (a := x.score) (b := y.score)
  inf_le_right x y := inf_le_right (a := x.score) (b := y.score)
  le_inf z x y := le_inf (a := x.score) (b := y.score) (c := z.score)


@[simp] theorem cut_sup (x y : Flag A) (t) : (x ⊔ y).cut t = x.cut t ⊔ y.cut t := rfl
@[simp] theorem cut_inf (x y : Flag A) (t) : (x ⊓ y).cut t = x.cut t ⊓ y.cut t := rfl

theorem le_iff : x ≤ y ↔ ∀ t, x.cut t ≤ y.cut t :=
  ⟨fun h _ => h _, fun h t => by simpa only [cut,neg_neg] using h (-t)⟩

theorem eq (h : ∀ t, x.cut t = y.cut t) : x = y :=
  le_antisymm (le_iff.mpr fun t => (h t).le) (le_iff.mpr fun t => (h t).ge)

theorem bot (x : Flag A) : ∀ᶠ t in atBot, x.cut t = ⊥ := by
  obtain ⟨_,b,h⟩ := x.bounded
  filter_upwards [eventually_lt_atBot (-b)] with t ht using h.ge_eq_bot (by linarith)

theorem top (x : Flag A) : ∀ᶠ t in atTop, x.cut t = ⊤ := by
  obtain ⟨a,_,h⟩ := x.bounded
  filter_upwards [eventually_ge_atTop (-a)] with t ht using h.ge_eq_top (by linarith)

theorem l1 (x : Flag A) : x.score.L1 := x.bounded.l2.l1

def layer (x : Flag A) (t : ℝ) := rk (x.cut t) - if -t ≤ 0 then A.vol else 0


theorem layer_int (x : Flag A) : Integrable x.layer := by
  have h := (Score.mean_by_layer x.l1).1
  exact ((Measure.measurePreserving_neg volume).integrable_comp h.1).mpr h

theorem layer_mean (x : Flag A) : x.score.mean = ∫ t, x.layer t :=
  (Score.mean_by_layer x.l1).2.trans ((Measure.measurePreserving_neg volume).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun t => rk (x.score.ge t) - if t ≤ 0 then A.vol else 0)).symm

instance : Ranked (Flag A) where
  rk x := x.score.mean / A.vol
  rk_strictMono := by
    intro x y h
    apply (div_lt_div_iff_of_pos_right A.pos).mpr
    exact lt_of_not_ge fun k => h.ne (Flag.ext (Score.eq_of_le_of_mean_ge x.l1 y.l1 h.le k))
  rk_sup_add_rk_inf x y := by
    rw [← add_div, ← add_div, layer_mean,layer_mean,layer_mean,layer_mean,
      ← integral_add (layer_int _) (layer_int _), ← integral_add (layer_int _) (layer_int _)]
    refine congrArg (· / A.vol) (integral_congr_ae (.of_forall fun t => ?_))
    simp only [layer, cut_sup, cut_inf]
    linarith [rk_sup_add_rk_inf (x.cut t) (y.cut t)]

theorem rank (x : Flag A) : rk x = x.score.mean / A.vol := rfl

theorem layer_sub (x y : Flag A) (t) :
    x.layer t - y.layer t = rk (x.cut t) - rk (y.cut t) :=
  sub_sub_sub_cancel_right ..

theorem int (x y : Flag A) : Integrable (fun t => gap (x.cut t) (y.cut t)) :=
  (x.layer_int.sub (x⊓y).layer_int).congr (.of_forall fun t => x.layer_sub (x⊓y) t)


theorem gap_mul (x y : Flag A) : gap x y * A.vol = ∫ t, gap (x.cut t) (y.cut t) := by
  rw [gap, rank,rank, ← sub_div, div_mul_cancel₀ _ A.pos.ne', layer_mean,layer_mean,
    ← integral_sub x.layer_int (layer_int _)]
  exact integral_congr_ae (.of_forall fun t => x.layer_sub (x⊓y) t)

def shift (a : ℝ) (x : Flag A) : Flag A := ⟨_, x.bounded.addConst a⟩

theorem cut_shift (a) (x : Flag A) (t) : (shift a x).cut t = x.cut (t+a) := by
  simp [cut, shift, sub_eq_add_neg, add_comm]

def shiftIso (a : ℝ) : Flag A ≃o Flag A where
  toFun := shift a
  invFun := shift (-a)
  left_inv _ := eq fun _ => by simp [cut_shift]
  right_inv _ := eq fun _ => by simp [cut_shift]
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, le_iff, cut_shift]
    exact ⟨fun h t => by simpa using h (t-a), fun h _ => h _⟩

def mix (t : Fraction) (x y : Flag A) : Flag A :=
  ⟨_, (x.bounded.scale (1-t.val)).add (y.bounded.scale t.val)⟩

theorem mix_on {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω A.L} {f g : Ω → ℝ}
    (hx : G.Realizes x.score f) (hy : G.Realizes y.score g) (t : Fraction) :
    G.Realizes (mix t x y).score (fun u => (1-t.val)*f u + t.val*g u) :=
  (hx.scale (sub_nonneg.mpr t.property.2.le)).add (hy.scale t.property.1.le)


instance : Window (Flag A) where
  roll := shiftIso
  roll_zero x := eq fun t => (cut_shift 0 x t).trans (by rw [add_zero])
  roll_roll a b x := by
    change shift a (shift b x) = shift (a+b) x
    exact eq fun _ => by rw [cut_shift,cut_shift,cut_shift,add_assoc]
  roll_mono := by
    intro a b h x
    change shift a x ≤ shift b x
    exact le_iff.mpr fun _ => by rw [cut_shift,cut_shift]; exact x.mono (by linarith)
  reach x y := by
    obtain ⟨a,ha⟩ := x.bot.exists
    obtain ⟨b,hb⟩ := y.top.exists
    refine ⟨b-a, le_iff.mpr fun t => ?_⟩
    change _ ≤ (shift _ y).cut _
    rw [cut_shift]
    rcases le_total t a with h|h
    · exact (x.mono h).trans (ha.trans_le bot_le)
    · exact le_top.trans (hb.symm.trans_le (y.mono (by linarith)))
  rk_roll a x := by
    rw [rank,rank]
    change (x.score.addConst a).mean / _ = _
    rw [Score.addConst_eq_add, Score.mean_add x.l1 (Score.bounded_constant a).l2.l1,
      Score.mean_constant, add_div, show rk (⊤ : A.L) = A.vol from rfl,
      mul_div_cancel_left₀ _ A.pos.ne']
  blend := mix
  blend_self t x := by
    have h := x.score.realizes_fst x.score
    exact Flag.ext ((mix_on h h t).eq_of h fun _ => by ring)
  blend_mono := by
    intro t x y z w hx hz
    exact add_le_add (Score.scale_mono (show x.score ≤ y.score from hx) _)
      (Score.scale_mono (show z.score ≤ w.score from hz) _)

  blend_roll t a b x y := by
    have u := x.score.realizes_fst y.score
    have v := x.score.realizes_snd y.score
    exact Flag.ext ((mix_on (x := shift a x) (y := shift b y)
      (u.addConst a) (v.addConst b) t).eq_of ((mix_on u v t).addConst _) fun _ => by ring)
  rk_blend t x y := by
    rw [rank,rank,rank]
    change (x.score.scale (1-t.val) + y.score.scale t.val).mean / _ = _
    rw [Score.mean_add (x.bounded.scale _).l2.l1 (y.bounded.scale _).l2.l1,
      Score.mean_scale _ (sub_nonneg.mpr t.property.2.le), Score.mean_scale _ t.property.1.le]
    ring

@[simp] theorem cut_roll (a) (x : Flag A) (t) : (roll a x).cut t = x.cut (t+a) :=
  cut_shift ..

end Flag

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
