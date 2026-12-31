module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Batch.Paint
public import OAI.NumberTheory.Langlands.AR.Maps
public import OAI.NumberTheory.Langlands.Close
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Layers in windows

Through decoding the loom window, the painted layer of height b-a
is read in window [a,b]. We call the resulting track the loop.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open EN Arrows Fold Thick Filter
open scoped Ac

set_option linter.unusedSectionVars false

variable [EngineRoom] [EmAtlasTheorem] [AtlasTheorem]
    {V : Type} {n : V → ℝ}

variable (L : Loom n) (v : V)

lemma loomGauge : Gauge (L.world.loc v) := ⟨L.rate_loc v⟩

attribute [local instance] loomGauge

namespace Decode

variable (X : plan.rows) (a b : ℝ)

/-- Read with lower endpoint reset to zero. -/
def read (u) := shift (L.read v X a b u) (-a)

lemma le (u w) : read L v X a b u ≤ read L v X a b w ↔ u ≤ w := by
  rw [read, read, shift_le_shift_iff, L.read_le_read]

lemma inj : Function.Injective (read L v X a b) := fun _ _ h =>
  le_antisymm ((le ..).mp h.le) ((le ..).mp h.ge)

lemma bot : read L v X a b ⊥ = 0 := by
  rw [read,L.read_bot, ← Em.shift_origin, shift_shift, add_neg_cancel, shift_zero]

lemma top : read L v X a b ⊤ = Em.c _ _ (max (b-a) 0) := by
  rw [read,L.read_top, ← Em.shift_origin, shift_shift, max_comm a b,
    ← max_add_add_right, add_neg_cancel, Em.shift_origin]; rfl

lemma nonneg (u) : 0 ≤ read L v X a b u :=
  (bot ..).symm.trans_le ((le ..).mpr bot_le)

lemma high (u) : read L v X a b u ≤ Em.c _ _ (max (b-a) 0) :=
  ((le ..).mpr le_top).trans_eq (top ..)

lemma inf (u w) : read L v X a b (u ⊓ w) = read L v X a b u ⊓ read L v X a b w := by
  simp only [read,L.read_inf,shift_inf]

lemma sup (u w) : read L v X a b (u ⊔ w) = read L v X a b u ⊔ read L v X a b w := by
  simp only [read,L.read_sup,shift_sup]

lemma rank (u) : rk (read L v X a b u) = rk u := by
  change _ = (len (L.ar.L v)).sb u
  rw [read,rk_shift,L.len_sb,Em.mass_eq]; ring

lemma onto (y) (lo : 0 ≤ y) (hi : y ≤ Em.c _ _ (max (b-a) 0)) :
    ∃ u, read L v X a b u = y := by
  have h : shift y a ∈ Set.range (L.read v X a b) := by
    rw [L.range_read]
    refine ⟨shift_le_shift_iff.mpr lo, ?_⟩
    have k := top L v X a b
    rw [read,L.read_top] at k
    exact shift_le_iff.mpr (hi.trans_eq k.symm)
  obtain ⟨u,e⟩ := h
  exact ⟨u,by simp [read,e]⟩

lemma move (u t) : read L v X (a+t) (b+t) ((L.stationary.clock v X).move t u) =
    read L v X a b u := by
  rw [read,L.read_move,shift_shift,show t + -(a+t) = -a by ring]
  rfl

lemma ch {c d} (h : a ≤ c) (k : b ≤ d) (u) :
    read L v X c d (((L.ar.win v X).ch a b c d).push u) =
      0 ⊔ shift (read L v X a b u) (-(c-a)) := by
  rw [read,L.read_push _ _ _ _ h k, read, shift_sup, ← Em.shift_origin, shift_shift,
    shift_shift, add_neg_cancel, shift_zero, show -a + -(c-a) = -c by ring, sup_comm]

lemma back {d} (hab : a ≤ b) (h : b ≤ d) (u) :
    read L v X a b (((L.ar.win v X).ch a b a d).pull u) =
      read L v X a d u ⊓ Em.c _ _ (b-a) := by
  rw [read,L.read_pull _ _ _ _ le_rfl h, shift_inf, max_eq_right hab, ← Em.shift_origin, shift_shift]
  rfl

variable (Y : plan.rows)

lemma push (f : Mor X Y) (u) :
    read L v Y a b ((((L.ar.win v).map f).seg a b).push u) =
      send f (read L v X a b u) := by
  obtain ⟨g,rfl⟩ := plan.dual_surjective _ _ f
  rw [send_dual]
  obtain ⟨w,e⟩ := onto L v Y a b _ (Feed.nonneg ..)
    (Feed.cap tuned g (le_max_right ..) (high L v X a b u))
  suffices w = (((L.ar.win v).map (plan.dual Y X g)).seg a b).push u by
    rw [← this, e]
  refine eq_of_forall_ge_iff fun z => ?_
  rw [← le L v Y a b w z,e,Feed.le_iff _ _ (nonneg ..), L.test, read, read,
    Em.state_shift,Em.state_shift,emit_warm_iff]

end Decode

namespace Batch

variable {L v} {K : GField} {q : Nat.Primes} [Fact q.val.Prime]
    {gs : ℕ → Geo finiteKit} [∀ j, Control (gs j)] [∀ j, Split (gs j)]
    (B : Batch gs q) (l : GeoLimit gs (L.world.loc v))
    (w : Site K q) (p : Nat.Primes) (D : ℝ)
    {x y : StepProfile K.G} {d e : ℝ} {δ ε : Digits}

/-- Painted loop. -/
def loop (x : StepProfile K.G) (d : ℝ) :
    Win.Track (L.ar.win v (L.desk.tile K p D)) :=
  fun a b => (Decode.onto L v (L.desk.tile K p D) a b _
    (B.low l w p D x d (b-a)) (B.cap l w p D x d (b-a))).choose

lemma read (x d a b) :
    Decode.read L v (L.desk.tile K p D) a b (B.loop l w p D x d a b) =
      B.paint l w p D x d (b-a) :=
  (Decode.onto L v (L.desk.tile K p D) a b _
    (B.low l w p D x d (b-a)) (B.cap l w p D x d (b-a))).choose_spec

lemma loop_mono (h : x ≤ y) (le : d ≤ e) :
    B.loop l w p D x d ≤ B.loop l w p D y e := by
  intro a b
  rw [← Decode.le,read,read]
  exact B.mono l w p D h le le_rfl

lemma loop_move (x d a b t) :
    (L.stationary.clock v _).move t (B.loop l w p D x d a b) =
      B.loop l w p D x d (a+t) (b+t) := by
  apply Decode.inj
  rw [Decode.move,read,read,add_sub_add_right_eq_sub]

lemma loop_strict (hd : 0 ≤ d) (fit : w.P.cost x + d ≤ D) :
    Win.Strict _ (B.loop l w p D x d) (x.mass + K.d * d) where
  isSub := by
    intro a b c z h k
    rw [← Decode.le,Decode.ch _ _ _ _ _ h k,read,read]
    erw [B.drop l w p D x d _ (sub_nonneg.mpr h)]
    exact B.mono l w p D le_rfl le_rfl (by linarith only [k])
  pull := by
    intro a b c h k
    apply Decode.inj
    rw [Decode.back _ _ _ _ _ h k,read,read]
    exact B.trim l w p D hd fit (sub_nonneg.mpr h) (sub_le_sub k le_rfl)
  push := by
    intro a b c h k
    apply Decode.inj
    rw [Decode.ch _ _ _ _ _ h le_rfl,read,read]
    erw [B.drop l w p D x d _ (sub_nonneg.mpr h),
      show c - a - (b - a) = c - b by ring]
  len := by
    intro a b h
    change rk (B.loop l w p D x d a b) = _
    rw [← Decode.rank,read]
    erw [B.rank l w p D hd fit,max_eq_left (sub_nonneg.mpr h),mul_comm]

lemma loop_zero (d) :
    B.loop l w p D 0 d = L.ar.sp v (L.desk.digit K p D q d) := by
  funext a b
  unfold Desk.digit
  rw [L.flat.sp_push_zero _ (L.flat.d_top _), AR.sp_top]
  apply Decode.inj
  rw [read,digit]
  rw [AR.winAt_map, Decode.push, Decode.top]
  rfl

lemma loop_project (x) (hd : 0 ≤ d) {D'} (h : Desk.Cut D D' δ) (a b) :
    (((L.ar.win v).map (L.desk.proj K p D D' δ)).seg a b).push
      (B.loop l w p D x (d + δ q) a b) =
      B.loop l w p D' x d a b := by
  apply Decode.inj
  rw [Decode.push,read,read]
  exact B.project_paint l w p D x hd _ h

private lemma separate {I : Type} (x y : StepProfile I) :
    ∃ z u, z ≤ x ∧ u ≤ y ∧ z ⊔ u = x ⊔ y ∧ Disjoint z u := by
  let z : StepProfile I :=
    ⟨fun s i => if y s i ≤ x s i then x s i else 0,
      x.compactStep.map₂ y.compactStep (fun a b i => if b i ≤ a i then a i else 0) (by simp),
      fun s i => by split; exact x.nonneg s i; exact le_rfl⟩
  let u : StepProfile I :=
    ⟨fun s i => if y s i ≤ x s i then 0 else y s i,
      x.compactStep.map₂ y.compactStep (fun a b i => if b i ≤ a i then 0 else b i) (by simp),
      fun s i => by split; exact le_rfl; exact y.nonneg s i⟩
  refine ⟨z,u,?_,?_,?_,StepProfile.disjoint_iff.mpr ?_⟩
  · intro s i; change (if _ then _ else _) ≤ x s i; split; exact le_rfl; exact x.nonneg ..
  · intro s i; change (if _ then _ else _) ≤ y s i; split; exact y.nonneg ..; exact le_rfl
  · ext s i
    change max (if _ then _ else _) (if _ then _ else _) = max (x s i) (y s i)
    split
    · rw [max_eq_left (x.nonneg ..),max_eq_left (by assumption)]
    · rw [max_eq_right (y.nonneg ..),max_eq_right (le_of_not_ge (by assumption))]
  · intro s i
    change (if _ then _ else _) = (0:ℝ) ∨ (if _ then _ else _) = (0:ℝ)
    split <;> simp

lemma loop_rank (hd : 0 ≤ d) (fit : w.P.cost x + d ≤ D) (a b) :
    rk (B.loop l w p D x d a b) = (x.mass + K.d*d)*max (b-a) 0 := by
  rw [← Decode.rank, read]
  exact B.rank l w p D hd fit _

lemma loop_clash {c k} (h : w.SplitCost x y d c k)
    (hd : 0 ≤ d) (fit : w.P.cost (x ⊔ y) + d ≤ D) (a b) :
    rk (B.loop l w p D x 0 a b ⊓ B.loop l w p D y d a b) ≤ c*k*x.cost := by
  rw [← Decode.rank,Decode.inf,read,read]
  exact B.clash l w p D h hd fit _

lemma loop_join (hd : 0 ≤ d) (he : 0 ≤ e) (fit : w.P.cost (x ⊔ y) + max d e ≤ D) :
    Win.Close (B.loop l w p D (x ⊔ y) (max d e))
      (B.loop l w p D x d ⊔ B.loop l w p D y e) := by
  wlog de : d ≤ e generalizing d e x y
  · rw [sup_comm x y, max_comm d e, sup_comm (B.loop l w p D x d)]
    exact this he hd (by rwa [sup_comm y x,max_comm e d]) (le_of_not_ge de)
  rw [max_eq_right de] at fit ⊢
  obtain ⟨z,u,hz,hu,eq,h⟩ := separate x y
  obtain ⟨c,k,i⟩ := w.disjoint h e
  apply Win.Close.symm
  refine Win.Close.of_le (g := fun _ => c*k*z.cost)
    (tendsto_const_nhds.div_atTop tendsto_id) (Eventually.of_forall fun t => ?_)
  simp only [Pi.sup_apply]
  rw [dist_eq_rdist, rdist_of_le (sup_le
    (B.loop_mono l w p D le_sup_left de 0 t)
    (B.loop_mono l w p D le_sup_right le_rfl 0 t))]
  refine le_trans (sub_le_sub le_rfl (rk_mono (sup_le_sup
    (B.loop_mono l w p D hz hd 0 t) (B.loop_mono l w p D hu le_rfl 0 t)))) ?_
  rw [← eq] at fit ⊢
  apply le_trans _ (B.loop_clash l w p D i he fit 0 t)
  rw [sub_le_iff_le_add, add_comm, rk_sup_add_rk_inf]
  have hp : 0 < w.P.L := w.log.symm ▸ Mesh.L_pos q
  rw [B.loop_rank l w p D he fit,
    B.loop_rank l w p D le_rfl ((add_le_add (w.P.cost_mono hp le_sup_left) he).trans fit),
    B.loop_rank l w p D he ((add_le_add (w.P.cost_mono hp le_sup_right) le_rfl).trans fit),
    StepProfile.mass_sup h]
  exact le_of_eq (by ring)

end Batch
end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
