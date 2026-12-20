module

public import OAI.NumberTheory.ShaFiniteness.Ops.States
public import OAI.NumberTheory.ShaFiniteness.Flags.MeterRename
public import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag
public import OAI.NumberTheory.ShaFiniteness.Flags.ChamberLevel

/-!
# Grading into a pair of squares

`Grading` records how the grading on cuts interacts with rank and
the surviving meter levels. Push to flags and give each output its
meter. To avoid folding the Euclidean apartment it is enough to see
that complementary survivor levels stay complementary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Model
open OAI.NumberTheory.HeckeWeil.AR

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    (S : Model D) (e : ℕ ↪ ℕ)

structure Grading where
  out : Bool → FS D
  wt : Bool → ℝ
  pos (i) : 0 < wt i
  sum_one : ∑ i, wt i = 1
  g (i : Bool) : S.states → (out i).states
  mono (i) : Monotone (g i)
  top (i) : g i ⊤ = ⊤
  len_eq (a) : ∑ i, wt i * len (g i a) = len a
  gate (i k a) : g i (S.motion (Gate.rename e k) a) = (out i).motion k (g i a)
  cheap (i) {a} (ha : S.meter.Level (Set.range e) a) : (out i).Cheap (g i a)
  len_level (i) {a} (ha : S.meter.Level (Set.range e) a) :
    len (g i a) = len a
  cover (i) {a b} (ha : S.meter.Level (Set.range e) a)
      (hb : S.meter.Level (Set.range e) b) (c : IsCompl a b) :
    g i a ⊔ g i b = ⊤

namespace Grading

variable {S e} (f : S.Grading e)

def weights (i : Bool) : {r : ℝ // 0 < r} := ⟨f.wt i, f.pos i⟩

abbrev L := WProd (fun i => (f.out i).states) f.weights
abbrev X := F f.L

def both (a : S.states) : f.L := WProd.mk fun i => f.g i a

lemma grade : Grade 1 f.both where
  nonneg := zero_le_one
  top := WProd.ext f.top
  mono _ _ h i := f.mono i h
  len_eq a := (f.len_eq a).trans (one_mul _).symm

lemma g_push (i) : Push (f.wt i)⁻¹ (f.g i) := by
  rw [← mul_one (f.wt i)⁻¹]
  exact (WProd.push_eval i).comp f.grade.toPush

def G (i) : S.State → (f.out i).State := pushF (f.g i)

lemma cut_G (i x t) : cut (f.G i x) t = f.g i (cut x t) := (f.g_push i).cut_push ..

lemma G_indic (i a) : f.G i (indic a) = indic (f.g i a) := (f.g_push i).push_ind _

lemma continuous_G (i) : Continuous (f.G i) := (f.g_push i).continuous_push

def allG : S.State → f.X := pushF f.both

lemma cut_allG (x t) : cut (f.allG x) t = f.both (cut x t) :=
  f.grade.toPush.cut_push ..

lemma get_allG (x i) : WProd.get (f.allG x) i = f.G i x := by
  exact cut_ext fun t => by rw [WProd.cut_get, cut_allG, cut_G]; rfl

lemma continuous_allG : Continuous f.allG := f.grade.toPush.continuous_push

lemma len_allG (x) : len (f.allG x) = len x :=
  (f.grade.len_push x).trans (one_mul _)

lemma size_allG (x) : size (f.allG x) = size x :=
  (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
    ((f.grade.size_push_sq x).trans (one_mul _))

lemma le_pair (x y) : pair x y ≤ pair (f.allG x) (f.allG y) :=
  (one_mul _).symm.trans_le (f.grade.le_pair_push x y)

lemma len_G (x) : ∑ i, f.wt i * len (f.G i x) = len x := by
  have h := WProd.len_get (f.allG x)
  simp_rw [get_allG, len_allG] at h
  exact h.symm

lemma size_G (x) : ∑ i, f.wt i * size (f.G i x) ^ 2 = size x ^ 2 := by
  have h := WProd.size_sq_get (f.allG x)
  simp_rw [get_allG, size_allG] at h
  exact h.symm

lemma law_level (i) {x} (hx : ∀ t, S.meter.Level (Set.range e) (cut x t)) :
    displ 0 (f.G i x) = displ 0 x := by
  have h (t) : len (cut (f.G i x) t) = 1 * len (cut x t) := by
    rw [cut_G, one_mul]
    exact f.len_level i (hx t)
  simpa using marginal_scale zero_le_one h

lemma G_act (i k x) : f.G i ((S.meter.rename e).act k x) =
    gateAct (f.out i).motion k (f.G i x) := by
  change f.G i (gateAct S.meter.action _ x) = _
  rw [S.action]
  exact (f.g_push i).push_gateAct (f.gate i k) x

private lemma both_inf {a b} (ha : S.meter.Level (Set.range e) a)
    (hb : S.meter.Level (Set.range e) b) (c : IsCompl a b) :
    f.both a ⊓ f.both b = ⊥ := by
  have top : f.both a ⊔ f.both b = f.both ⊤ := by
    rw [f.grade.top]
    exact WProd.ext fun i => f.cover i ha hb c
  apply len_eq_zero.mp
  have h := len_val (f.both a) (f.both b)
  rw [top, f.grade.len_eq, f.grade.len_eq, f.grade.len_eq, ← mul_add, ← len_val,
    c.inf_eq_bot, c.sup_eq_top, len_bot, zero_add] at h
  exact (add_eq_right.mp h)

lemma preserves_opp {x y} (hx : S.meter.Ch (Set.range e) x)
    (hy : S.meter.Ch (Set.range e) y) (h : cadd x y = 0) :
    cadd (f.allG x) (f.allG y) = 0 := by
  by_cases hx0 : x = 0
  · subst x
    simp [show f.allG 0 = 0 from f.grade.toPush.push_zero, show y = 0 by simpa using h]
  refine eq_of_len_eq ?_ (by rw [len_cadd, len_allG, len_allG, ← len_cadd, h, len_zero, len_zero])
  rw [le_iff_cut]
  intro t; rw [cut_zero]
  split
  · exact le_top
  next ht =>
    rw [cut_cadd]
    refine iInf₂_le_of_le 0 (not_le.mp ht) (iSup_le fun s => ?_)
    rw [cut_allG, cut_allG, zero_sub]
    exact (f.both_inf (hx.level _) (hy.level _) (isCompl_cut h (hx.displ_singleton hx0 s))).le

local notation "m" => S.meter.rename e

variable (S e) in
lemma ch_renamed_dial (a) : S.meter.Ch (Set.range e) ((m).dial a) :=
  ⟨_,(Chamber.mk 1 a).rename_range e,(S.meter.eval_rename e _).symm.trans ((m).eval_one a)⟩

lemma pair_dial (a b) :
    pair (f.allG ((m).dial a)) (f.allG ((m).dial b)) = pair ((m).dial a) ((m).dial b) := by
  refine le_antisymm ?_ (f.le_pair ..)
  have h := f.preserves_opp (ch_renamed_dial S e a) (ch_renamed_dial S e (-a))
    (by rw [← (m).dial_add, add_neg_cancel, (m).dial_zero])
  have w := pair_cadd (f.allG ((m).dial a)) (f.allG ((m).dial (-a))) (f.allG ((m).dial b))
  rw [h, pair_zero_left] at w
  have z := (m).pair_dial_add a (-a) b
  rw [add_neg_cancel, (m).dial_zero, pair_zero_left] at z
  linarith [f.le_pair ((m).dial (-a)) ((m).dial b)]

lemma add_dial (i a b) :
    f.G i ((m).dial (a+b)) = cadd (f.G i ((m).dial a)) (f.G i ((m).dial b)) := by
  rw [← get_allG, ← get_allG, ← get_allG, ← WProd.get_cadd, (m).dial_add]
  congr 2
  apply f.grade.toPush.push_cadd
  change dist (f.allG _) (f.allG _) ^ 2 = _
  rw [dist_sq_eq, dist_sq_eq, pair_dial, size_allG, size_allG, one_mul]

lemma size_dial (i a) : size (f.G i ((m).dial a)) ^ 2 = size ((m).dial a) ^ 2 := by
  have h := f.law_level i (ch_renamed_dial S e a).level
  have k : dist (0 : (f.out i).State) (f.G i ((m).dial a)) ^ 2 =
      1 * dist 0 ((m).dial a) ^ 2 :=
    dist_sq_of_displ zero_le_one (by simpa)
  rwa [dist_comm, dist_comm 0, one_mul] at k

lemma dist_dial (i a b) :
    dist (f.G i ((m).dial a)) (f.G i ((m).dial b)) ^ 2 =
      rate (f.out i).State * varianceBits (a-b) := by
  conv_lhs => rw [← sub_add_cancel a b]
  rw [add_dial, dist_cadd_right, size_dial, (m).size_dial_sq, S.rate_state,
    (f.out i).rate_state]

def model (i : Bool) : Model D where
  toFS := f.out i
  meter := {
    action := (f.out i).motion
    dial a := f.G i ((m).dial a)
    dial_zero := by rw [(m).dial_zero]; exact (f.g_push i).push_zero
    dial_dist_sq := f.dist_dial i
    dial_law a := by
      rw [f.law_level i (ch_renamed_dial S e a).level, (m).dial_law, S.rate_state, (f.out i).rate_state]
    pos A B g h := by rw [← G_act, Meter.act, (m).pos A B g h]
    neg A B g h := by rw [← G_act, Meter.act, (m).neg A B g h]
  }
  action := rfl
  cheap_dial a t := by
    change (f.out i).Cheap (cut (f.G i ((m).dial a)) t)
    rw [cut_G]
    exact f.cheap i ((ch_renamed_dial S e a).level t)

lemma eval_model (i c) :
    (f.model i).meter.eval c = f.G i (S.meter.eval (c.rename e)) :=
  (f.G_act i c.gate ((m).dial c.vec)).symm

end Grading
end OAI.NumberTheory.ShaFiniteness.Model
