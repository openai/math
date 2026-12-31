module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig.RigMove
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Sweep.SweepDigits
import OAI.NumberTheory.Langlands.AbelRebase

/-!
# The kit at hubs: basic laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig

open scoped Ac
open Filter Thick
open Request

variable {K P : GField} {r : Request K P}

section

variable {D : ℝ} {R : AR (weights P)} {S : R.Stationary} (B : Rig r D S)
variable (v : r.V)

@[implicit_reducible] def disk (s : ℝ) : Disk r v where
  D := D
  W := wide D (r.spur D v s)
  R := R
  S := S
  X := B.row (r.spur D v s)
  Q := B.room _ _
  mark := B.mark _
  digit := B.digit _
  digits := B.digits _

abbrev placeDiag := B.kit.loc v

abbrev project (s x l t) := B.atWin v l t (r.spur D v s) (r.node D x)

abbrev incl (s w J l t) := (R.shutterIncl v.val (B.target v s w J)).seg l t

lemma emit_range (s w J x l t) :
    (((B.placeDiag v).emit s w J x).seg l t).range =
      (B.project v s x l t).push ((B.disk v s).rect (J.profile w) l t) :=
  R.flash_range ..

private lemma clock (S : R.Stationary) (q : FinPlace P) {X Y : R.C} (g : Mor X Y)
    (z a b) (U : Sb (R.win q X a b)) :
    (S.clock q Y).move z (((R.winAt q a b).map g).push U) =
      ((R.winAt q (a+z) (b+z)).map g).push ((S.clock q X).move z U) := by
  rw [S.move_eq, S.move_eq]
  exact (S.shift_exact q z).rebase_push
    (e := ((S.iso q z).app X).seg a b) (e' := ((S.iso q z).app Y).seg a b)
    (congrArg (fun f => Mor.seg f a b) ((S.iso q z).natural g)) U

lemma move (s w J x z a b) :
    (S.clock v.val (B.kit.row x)).move z (((B.placeDiag v).emit s w J x).seg a b).range =
      (((B.placeDiag v).emit s w J x).seg (a+z) (b+z)).range := by
  rw [emit_range, emit_range]
  exact (clock S v.val (B.proj (r.spur D v s) (r.node D x)) z a b
    (R.sp v.val (B.target v s w J) a b)).trans (congrArg _ (S.move_sp ..))

end

namespace Wave

variable {I : Type} {F : Filter I}
    {D : I → ℝ} {R : I → AR (weights P)} {S : ∀ i, (R i).Stationary}
    {B : ∀ i, Rig r (D i) (S i)} (h : Wave F B)
variable (v : r.V)
include h

lemma spur (s) : ∀ᶠ i in F, Fit (D i) (r.spur (D i) v s) :=
  h.grow.eventually (spur_fit v s)

lemma node (x) : ∀ᶠ i in F, Fit (D i) (r.node (D i) x) :=
  h.grow.eventually (node_fit x)

lemma sweep (s) : Sweep F (fun i => (B i).disk v s) where
  root := h.grow
  width := (wide_spur v s).comp h.grow
  hub := (h.spur v s).mono fun i g => (h.law i).hub g v
  mark_mono {x y} le := by
    filter_upwards [h.spur v s, h.grow.eventually (eventually_admit r y)] with i g hy
    exact (h.law i).mono_mark g hy le

lemma len_row (x) : ∀ᶠ i in F,
    len _ ((R i).gen ((B i).kit.row x)) = K.d * max (width x) 0 := by
  filter_upwards [h.node x] with i g
  exact ((h.law i).rank g).trans (congrArg _ (wide_node ..))

variable {x : r.A → ℝ} {s t w u : ℝ} {J H : Band K.G}

lemma marker (hx : 0 ≤ width x) (w J a b) :
    ∀ᶠ i in F, ((((B i).placeDiag v).emit (r.world.hub v x) w J x).seg a b).range ≤
      (R i).sp v.val ((B i).kit.mark x w J) a b := by
  filter_upwards [h.spur v (r.world.hub v x), h.node x] with i g j
  rw [emit_range]
  exact (R i).sp_naturalAt v.val _
    ((h.law i).push_mark g j (spur_le_node hx le_rfl j.1) (J.profile w)).le a b

private lemma target_le (ht : t ≤ s) (hu : w ≤ u) (hj : J ≤ H) : ∀ᶠ i in F,
    ((B i).gen (r.spur (D i) v s) (r.spur (D i) v t)).push ((B i).target v s w J)
      ≤ (B i).target v t u H := by
  filter_upwards [h.spur v s, h.spur v t,
    (h.sweep v t).mark_mono (Band.profile_mono hj hu)] with i g j m
  exact ((h.law i).push_mark g j (spur_anti ht) (J.profile w)).le.trans m

lemma send_range (s : ℝ) (hu : w ≤ u) (hj : J ≤ H) (a b) : ∀ᶠ i in F,
    ((B i).incl v s u H a b).push ((((B i).placeDiag v).send s w J s u H).seg a b).range =
      ((B i).disk v s).rect (J.profile w) a b := by
  filter_upwards [h.spur v s, h.target_le v (le_refl s) hu hj] with i g m
  exact (R i).beam_range _ m ((h.law i).map_self v g) a b

lemma rk_target (s w J) : ∀ᶠ i in F,
    rk ((B i).target v s w J) = K.d * mass (max w 0) J :=
  ((h.sweep v s).rk_mark (J.profile w)).mono fun _ hi => hi.trans (Sweep.mass_profile J w)

omit h in
lemma up {y : r.A → ℝ} (hyx : y ≤ x) (hy : 0 ≤ width y) : 0 ≤ width x :=
  hy.trans (Finset.sum_le_sum fun i _ => hyx i)

theorem basic :
    PlaceDiagram.EarlyBasic F (fun i => (B i).placeDiag v) r.world v K.d where
  slab x := by
    filter_upwards [h.len_row x] with i e
    rw [← e]
    exact (R i).win_law ..
  shrink_self {x} _ := (h.node x).mono fun i g => (h.law i).map_self v g
  shrink_trans {x y z} hyx hzy hz := by
    filter_upwards [h.node x, h.node y, h.node z] with i g j k
    exact (h.law i).map_trans v g j k (node_anti hyx (up hzy hz)) (node_anti hzy hz)
  shrink_epi {x y} hyx hy l t := by
    filter_upwards [h.node x, h.node y] with i g j
    exact (h.law i).at_epic v l t g j (node_anti hyx hy)
  crt {x y z} e hw l t := by
    subst x
    filter_upwards [h.node (y ⊔ z), h.node y, h.node z, h.node (y ⊓ z)] with i g j k n
    rw [(node_inf_sup hw).1] at n
    exact (h.law i).at_crt v l t g j k (node_inf_sup hw).2 n
  jet s w J := by
    filter_upwards [h.rk_target v s w J] with i e
    rw [← e]
    exact (R i).shutterLaw ..
  send_self s w J := by
    filter_upwards [h.spur v s, h.target_le v (le_refl s) (le_refl w) (le_refl J)]
      with i g m
    exact (R i).beam_aid _ m ((h.law i).map_self v g)
  send_trans {r s t _ _ _ _ _ _} hs ht hw hu hj hk := by
    filter_upwards [h.spur v r, h.spur v s, h.spur v t,
      h.target_le v hs hw hj, h.target_le v ht hu hk,
      h.target_le v (ht.trans hs) (hw.trans hu) (hj.trans hk)] with i g j k m n o
    exact (R i).beam_seq _ m n o ((h.law i).map_trans v g j k (spur_anti hs) (spur_anti ht))
  send_mono s {_ _ _ _} hw hj a b := by
    filter_upwards [h.spur v s, h.target_le v (le_refl s) hw hj] with i g m
    exact (R i).beam_monic _ m ((h.law i).map_self v g) a b
  send_emit {x r s _ _ _ _} hx hs hr hw hj := by
    filter_upwards [h.spur v r, h.spur v s, h.node x, h.target_le v hs hw hj]
      with i g j k m
    exact (R i).beam_flash _ m
      ((h.law i).map_trans v g j k (spur_anti hs) (spur_le_node hx hr k.1))
  emit_shrink {x y s} hyx hy hs _ _ := by
    filter_upwards [h.spur v s, h.node x, h.node y] with i g j k
    exact (R i).flash_seq _ ((h.law i).map_trans v g j k
      (spur_le_node (up hyx hy) hs j.1) (node_anti hyx hy))

end Wave
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig
