module

public import OAI.NumberTheory.Langlands.EN.Socket.Pole
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.EN.Socket.View
import OAI.NumberTheory.Langlands.PassiveLine
import OAI.NumberTheory.Langlands.PassiveSmooth
import OAI.NumberTheory.Langlands.EN.ReadLine

/-!
# Reading graphs

An operator from one wire to another gives a graph idempotent
(the "swivel"). Its negative pole is just the first-factor
negative reading. Hence on a solid screen we can reflect in the
origin to see the graph point has Gaussian displacement law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands
open scoped Langlands.Ac

namespace AF

variable {C D : Ac} (F : AF C D) {X Y : C}
variable (f : Mor (F X) (F Y))

open Langlands.bip

/-- Projection onto the graph along the second summand. -/
def swivel : Mor (F (bip X Y)) (F (bip X Y)) :=
  F.map fst ≫ₐ (F.map inl + (f ≫ₐ F.map inr))

lemma swivel_idem : IsIdempotentElem (F.swivel f) := by
  have : ((F.map (inl (Y := Y))) + (f ≫ₐ F.map inr)) ≫ₐ F.map fst = aid (F X) := by
    rw [Mor.add_seq, Mor.seq_assoc, ← F.map_seq, ← F.map_seq]
    simp
  rw [IsIdempotentElem, Mor.mul_def, swivel, Mor.seq_assoc, ← Mor.seq_assoc _ (F.map fst), this,
    Mor.aid_seq]

variable [Abel D]

lemma swivel_pair (x y) : F.swivel f (F.pair x y) = F.pair x (f x) := by
  rw [swivel, Mor.seq_apply, fst_pair, Mor.add_apply, Mor.seq_apply]
  rfl

lemma range_swivel : (F.swivel f).range = F.graphSb f := by
  apply Sb.ext
  rw [F.forall_pair]
  intro x y
  rw [Mor.mem_range, F.exists_pair]
  simp [F.swivel_pair]

lemma ker_swivel : (F.swivel f).ker = F.prodSb ⊥ ⊤ := by
  apply Sb.ext
  rw [F.forall_pair]
  intro x y
  rw [Mor.mem_ker, F.swivel_pair, ← F.pair_zero_zero X Y, pair_inj]
  simp +contextual

end AF


namespace EN.Socket

open Langlands.ALab Langlands.Arrows.Scene.Windows

variable {K : LabelKit} {G : Geo K} (S : Socket G) [Env] [Control G] [Split G]
variable {A B : ALab K} (w : S.plan.Wire A) (v : S.plan.Wire B)
variable (f : Mor (S.box w) (S.box v))

/-- Projection onto the graph along the second summand. -/
def swivel : Mor (S.box (w.prod v)) (S.box (w.prod v)) :=
  S.W.inc.swivel f

/-- The graph point at width `t`. -/
def graphPoint (t : ℝ) : State G (A.prod B).lab :=
  (S.view t (w.prod v) ((S.W.dual t).graphSb ((S.W.eval t).map f))).state

lemma swivel_idem : IsIdempotentElem (S.swivel w v f) :=
  S.W.inc.swivel_idem f

lemma eval_swivel (t) :
    (S.W.eval t).map (S.swivel w v f) =
      (S.W.dual t).swivel ((S.W.eval t).map f) := by
  rw [swivel, AF.swivel, AF.swivel, AF.map_seq, AF.map_add, AF.map_seq,
    eval_map_inc, eval_map_inc, eval_map_inc]

lemma poles_pos_swivel (t) :
    (S.poles (w.prod v)).pt .pos (S.swivel w v f) t = S.graphPoint w v f t := by
  rw [poles_pos, eval_swivel, AF.range_swivel]
  rfl

lemma poles_neg_swivel {t} (ht : 0 ≤ t) :
    (S.poles (w.prod v)).pt .neg (S.swivel w v f) t =
      readLine G (.fst A.lab B.lab) (-t) := by
  rw [poles_neg, eval_swivel, AF.ker_swivel, S.view_prodSb, S.view_bot, S.view_top, max_eq_right ht]
  rw [Em.state_pair, Em.state_zero, Em.state_c, warm_tens, zero_warm, warm_anchor, add_neg_cancel,
    anchor_zero, readLine_fst]

lemma weight_swivel : (S.poles (w.prod v)).weight (S.swivel w v f) = rate G A.lab := by
  rw [← (S.poles_valid _).norm_one .neg (S.swivel_idem w v f).vreg,
    poles_neg_swivel _ _ _ _ zero_le_one, ← readLine_zero G (.fst A.lab B.lab), dist_readLine]
  simp [Real.sq_sqrt (rate_nonneg G A.lab)]

lemma dist_sq_graphPoint {t} (ht : 0 ≤ t) :
    dist (S.graphPoint w v f t) 0 ^ 2 = t ^ 2 * rate G A.lab := by
  rw [← poles_pos_swivel, (S.poles_valid _).norm .pos (S.swivel_idem w v f).vreg ht, weight_swivel]

variable {X : BTProb} [BT.Flat X]

lemma normal_graphPoint {s : Screen G (A.prod B).lab X} (hs : s.Solid) {t} (ht : 0 ≤ t) :
    s.Normal (S.graphPoint w v f t) := by
  have hi := (S.swivel_idem w v f).eq
  have hi' := (congrArg (· * _) hi).trans hi
  rw [← poles_pos_swivel]
  refine Screen.Normal.ray_dual ?_ (S.poles_valid _) ht (S.poles_tight _ hs.to_guard ..) hi' hi'
  rw [poles_neg_swivel _ _ _ _ ht]
  exact hs.normal ..

end EN.Socket

namespace EN.Screen

open Langlands.Lab
variable {K : LabelKit} {G : Geo K} {A B C : Lab K} {X : BTProb} {s : Screen G A X}

lemma pull_pull (e : Gate B A) (f : Gate C B) :
    (s.pull e).pull f = s.pull (f.trans e) :=
  Screen.ext _ _ <| fun _ => by rw [pull_view, pull_view, pull_view, push_trans]

lemma normal_pull (e : Gate B A) (x) : (s.pull e).Normal x ↔ s.Normal (push e x) := by
  have h : dist (push e x) 0 = dist x 0 := by rw [← push_zero G e, dist_push]
  constructor
  · intro q
    exact ⟨by rw [Tight, h]; exact q.tight,
      by rw [h]; exact q.gaussian⟩
  · intro q
    exact ⟨by rw [Tight, ← h]; exact q.tight,
      by rw [← h]; exact q.gaussian⟩

lemma Solid.pull (hs : s.Solid) (e : Gate B A) : (s.pull e).Solid where
  normal p t := by
    rw [normal_pull]
    exact (readLine_pull G p e.symm t) ▸ hs.normal (p.pull e.symm) t
  guard D f := by
    rw [pull_pull]
    exact hs.guard ..

end EN.Screen

namespace EN.Socket

open Langlands.ALab Langlands.Arrows.Scene.Windows

variable {K : LabelKit} {G : Geo K} (S : Socket G) [Env] [Control G] [Split G]
variable {A B C : ALab K} (w : S.plan.Wire A) (v : S.plan.Wire B)

lemma swivel_eq (f : Mor (S.box w) (S.box v)) :
    S.swivel w v f =
      S.boxExact w (w.prod v) (.inl A B) ≫ₐ
      (S.boxExact (w.prod v) w (.fst A B) + (f ≫ₐ S.boxExact (w.prod v) v (.snd A B))) := by
  rw [boxExact_def, boxExact_def, boxExact_def, w.exact_inl, w.exact_fst, w.exact_snd]
  rfl

lemma swivel_zero :
    S.swivel w v 0 = S.boxExact (w.prod v) (w.prod v) ((Hom.inl A B).comp (.fst A B)) := by
  rw [swivel_eq, Mor.zero_seq, add_zero, boxExact_comp]

lemma graphPoint_zero {t} (ht : 0 ≤ t) :
    S.graphPoint w v 0 t = readLine G (.fst A.lab B.lab) t := by
  let F := S.W.dual t
  have h : F.graphSb (0 : Mor (F w.row) (F v.row)) = F.prodSb ⊤ ⊥ := by
    apply Sb.ext
    intro x
    simp [eq_comm]
  rw [graphPoint, AF.map_zero, h, S.view_prodSb, S.view_bot, S.view_top,
    max_eq_right ht, Em.state_pair, Em.state_zero, Em.state_c, readLine_fst]

variable (u : S.plan.Wire (A.prod B)) (f : Mor (S.box w) (S.box v))

/-- The swivel on any wire for the product. -/
def turn : Mor (S.box u) (S.box u) :=
  S.boxExact w u (.inl A B) ≫ₐ
    (S.boxExact u w (.fst A B) + (f ≫ₐ S.boxExact u v (.snd A B)))

lemma turn_rewire :
    S.boxExact (w.prod v) u (.id _) ≫ₐ S.swivel w v f =
    S.turn w v u f ≫ₐ S.boxExact (w.prod v) u (.id _) := by
  rw [swivel_eq, turn, ← Mor.seq_assoc, ← S.boxExact_comp,
    Mor.seq_assoc _ (_ + (f ≫ₐ _)), Mor.add_seq, Mor.seq_assoc f,
    ← S.boxExact_comp, ← S.boxExact_comp]
  rfl

lemma turn_idem : IsIdempotentElem (S.turn w v u f) := by
  have hi : (S.boxExact (w.prod v) u (.id _)).IsIso := S.boxDual_fwd_isIso _ _ (.refl ..)
  have hs := (S.swivel_idem w v f).eq
  rw [Mor.mul_def] at hs
  rw [IsIdempotentElem, Mor.mul_def, ← hi.cancel_right, Mor.seq_assoc,
    ← turn_rewire, ← Mor.seq_assoc, ← turn_rewire, Mor.seq_assoc, hs]

lemma poles_turn (a t) : (S.poles u).pt a (S.turn w v u f) t =
    (S.poles (w.prod v)).pt a (S.swivel w v f) t := by
  have he := S.push_poles (w.prod v) u (.refl ..) (S.turn_rewire w v u f) a t
  simpa using he.symm

lemma poles_pos_turn (t) :
    (S.poles u).pt .pos (S.turn w v u f) t = S.graphPoint w v f t := by
  rw [poles_turn, poles_pos_swivel]

lemma poles_neg_turn {t} (ht : 0 ≤ t) :
    (S.poles u).pt .neg (S.turn w v u f) t = readLine G (.fst A.lab B.lab) (-t) := by
  rw [poles_turn, poles_neg_swivel _ _ _ _ ht]

lemma weight_turn : (S.poles u).weight (S.turn w v u f) = rate G A.lab := by
  rw [← (S.poles_valid _).norm_one .pos (S.turn_idem ..).vreg, poles_turn,
    (S.poles_valid _).norm_one .pos (S.swivel_idem ..).vreg, weight_swivel]

end EN.Socket
end OAI.NumberTheory.Langlands
