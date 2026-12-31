module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Loop
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Stripe

/-!
# Constructing canvases
-/

@[expose] public section
noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open EN Arrows Fold Thick Filter
open scoped Ac

set_option linter.unusedSectionVars false

variable [EngineRoom] [EmAtlasTheorem] [AtlasTheorem]
    {V : Type} {n : V → ℝ}
variable [DeskResults] {L : Loom n} {v : V}

attribute [local instance] loomGauge

lemma laws (L : Loom n) (K p) : L.desk.DigitsLaw K p :=
  (DeskResults.law L.regular).digits K p

namespace Batch

variable {K : GField} {q : Nat.Primes} [Fact q.val.Prime]
    {gs : ℕ → Geo finiteKit} [∀ j, Control (gs j)] [∀ j, Split (gs j)]
    (B : Batch gs q) (l : GeoLimit gs (L.world.loc v))
    (w : Site K q) (p : Nat.Primes) (D : ℝ)
    {x y : StepProfile K.G} {d e : ℝ} {δ ε : Digits}

/-- Add all digit stripes to the painted loop (the local stripe
is already present). -/
def canvas : Canvas L.desk K p v where
  phase := w.P
  plus d x δ := B.loop l w p d x (δ q) ⊔ L.ar.sp v (L.desk.digits K p d δ)

lemma zero (δ) :
    (B.canvas l w p).plus D 0 δ = L.ar.sp v (L.desk.digits K p D δ) := by
  simp only [canvas,B.loop_zero,sup_eq_right]
  exact fun a b => L.ar.sp_mono _ (Stripe.arm (laws L K p) D δ q) a b

lemma rect (x) :
    (B.canvas l w p).rect D x = B.loop l w p D x 0 := by
  simp only [Canvas.rect,canvas,Desk.digits,Finsupp.support_zero,Finset.sup_empty]
  funext a b
  rw [Pi.sup_apply, Pi.sup_apply, AR.sp_bot,sup_bot_eq]
  rfl

private lemma split_away (hδ : 0 ≤ δ) (q : Nat.Primes) :
    ∃ η : Digits, 0 ≤ η ∧ η q = 0 ∧ δ = Finsupp.single q (δ q) ⊔ η ∧
      δ.total = δ q + η.total := by
  let η := δ.erase q
  have k (r) (h : r ≠ q) : η r = δ r := Finsupp.erase_ne h
  have z : η q = 0 := by simp [η]
  refine ⟨η, ?_, z, ?_, ?_⟩
  · intro r
    by_cases h : r = q
    · subst r; simp [z]
    · rw [k r h]; exact hδ r
  · ext r
    by_cases h : r = q
    · subst r; simpa [z] using (show 0 ≤ δ q from hδ q)
    · simpa [h,k r h] using (show 0 ≤ δ r from hδ r)
  · have e : Finsupp.single q (δ q) + η = δ := by
      ext r
      by_cases h : r = q
      · subst r; simp [z]
      · simp [h,k r h]
    simpa using congrArg Digits.total e.symm

lemma plus_fit (hδ : 0 ≤ δ) (fit : w.P.cost x + δ.total ≤ D) :
    Win.Strict _ ((B.canvas l w p).plus D x δ) (x.mass + K.d * δ.total) := by
  obtain ⟨η,hη,z,split,e⟩ := split_away hδ q
  have q0 : 0 ≤ δ q := hδ q
  have f : w.P.cost x + δ q ≤ D :=
    (add_le_add le_rfl (Digits.le_total hδ q)).trans fit
  let D' := D - η.total
  have f' : w.P.cost x + δ q ≤ D' := by dsimp [D']; linarith only [e,fit]
  have cut : Desk.Cut D D' η :=
    ⟨(add_nonneg (w.P.cost_nonneg (w.log.symm ▸ Mesh.L_pos q) x) q0).trans f',
      hη,(sub_add_cancel ..).le⟩
  have width : η.total ≤ D := sub_nonneg.mp cut.nonneg
  have add := Stripe.add (laws L K p) D L.flat v (.single q (δ q)) η
  rw [← split, Stripe.single (laws L K p), ← B.loop_zero l w] at add
  simp only [canvas]
  rw [add, ← sup_assoc, sup_eq_left.mpr (B.loop_mono l w p D
    (show 0 ≤ x from bot_le) le_rfl), e,mul_add,← add_assoc]
  have k := L.ar.sp_strict v (L.desk.digits K p D η)
  rw [(laws L K p).len_digits _ hη,min_eq_right width,
    max_eq_left (Digits.total_nonneg hη)] at k
  refine strict_union (L.ar.win_law ..).toExact (B.loop_strict l w p D q0 f) k fun a b _ => ?_
  apply independent (((L.ar.win v).map (L.desk.proj K p D D' η)).seg a b)
  · have pr := B.loop_project l w p D x q0 cut a b
    rw [z,add_zero] at pr
    rw [pr,B.loop_rank l w p D' q0 f',B.loop_rank l w p D q0 f]
  · have e0 : L.desk.digits K p D' 0 = ⊥ := by simp [Desk.digits]
    simpa only [zero_add,e0,AR.sp_bot] using
      Stripe.cut (laws L K p) D L.flat v cut 0 a b

lemma canvas_law : (B.canvas l w p).Law L.stationary where
  fit h k := B.plus_fit l w p _ h k
  zero D _ _ := B.zero l w p D _
  project_plus h x _ q0 a b := by
    simp only [canvas,Pi.sup_apply,Finsupp.add_apply]
    rw [Mor.push_sup,B.loop_project l w p _ x (q0 q) h,
      Stripe.cut (laws L K p) _ L.flat _ h]
  clock D x _ _ a b t := by
    simp only [canvas,Pi.sup_apply]
    apply Decode.inj
    rw [← B.loop_move l w p D x _ a b t, ← L.stationary.move_sp v _ t a b,
      Decode.move, Decode.sup, Decode.sup, Decode.move, Decode.move]
  join {D x y δ ε} hd he fit := by
    have f := (add_le_add le_rfl (Digits.le_total (show 0 ≤ δ ⊔ ε from
      le_sup_of_le_left hd) q)).trans fit
    simp only [canvas,Finsupp.sup_apply]
    rw [Stripe.add (laws L K p) D L.flat, sup_sup_sup_comm
      (B.loop l w p D x (δ q)) _ (B.loop l w p D y (ε q))]
    exact (B.loop_join l w p D (hd q) (he q) f).sup (.refl _)

lemma under {K' : GField} (w' : Site K' q)
    (h : K ≤ K') (he : w'.emb.comp (GField.incl h) = w.emb) :
    (B.canvas l w p).Under (B.canvas l w' p) h := by
  intro d x ξ a b
  rw [rect,rect,← Decode.le,Decode.push,read,read]
  exact B.through l w p d w' h he ξ x 0 (b-a)

variable [BoxBranchAPI]

lemma run_loop {a b c f} (hd : 0 ≤ d) (h : w.Outrun x d y e f c)
    (le : b-a ≤ f*c) : B.loop l w p D x d a b ≤ B.loop l w p D y e a b := by
  rw [← Decode.le, read, read]
  exact B.runs l w p D hd h le

lemma contact : (B.canvas l w p).Contact q where
  apart {D x y} h fit a b := by
    rw [rect,rect]
    obtain ⟨_,c⟩ := w.apart h
    apply Eq.symm
    refine eq_of_le_of_rk_ge bot_le ?_
    rw [Sb.rk_bot]
    exact (B.loop_clash l w p D c le_rfl ((add_zero _).le.trans fit) a b).trans (by simp)
  away {D D' δ} h hq {x} _ a b := by
    rw [rect,rect]
    simpa only [hq,add_zero] using B.loop_project l w p D x le_rfl h a b
  cluster {D r j m c x y} h _ _ := by
    intro s t hs st _ a b le
    simp only [rect]
    obtain ⟨h₁,h₂⟩ := w.cluster h hs (hs.trans st)
    have le' : b-a ≤ (t-s)*m*(c*Real.exp r) := le.trans_eq (by ring)
    exact ⟨B.run_loop l w p D le_rfl h₁ le', B.run_loop l w p D le_rfl h₂ le'⟩
  digit {D r m x} hm hf hl _ := by
    have e : (B.canvas l w p).phase.L / (B.canvas l w p).phase.e = w.fee := by
      change w.P.L / (w.P.e:ℝ) = _
      rw [w.log]; rfl
    rw [e]
    dsimp only
    intro s t hs st _ a b le
    simp only [rect, ← B.loop_zero l w p D]
    obtain ⟨h₁,h₂⟩ := w.full hf hl hs (hs.trans st)
    have le' : b-a ≤ (t-s)*m*(w.fee*Real.exp r) := le.trans_eq (by ring)
    exact ⟨B.run_loop l w p D le_rfl h₁ le',
      B.run_loop l w p D (mul_nonneg hs (mul_nonneg hm w.fee_pos.le)) h₂ le'⟩
  deficit {D r j m c x y} h he hx hy {t} ht a b := by
    have ht' := sub_nonneg.mpr ht.2
    have hp : 0 < w.P.L := w.log.symm ▸ Mesh.L_pos q
    rw [rect,rect]
    have fit : w.P.cost (x.scale t ⊔ y.scale (1-t)) + 0 ≤ D := by
      rw [add_zero]
      apply (w.P.cost_sup_le hp ..).trans
      rw [w.P.cost_scale hp, w.P.cost_scale hp,max_eq_left ht.1,max_eq_left ht']
      exact (add_le_add (mul_le_mul_of_nonneg_left (show w.P.cost x ≤ D from hx) ht.1)
        (mul_le_mul_of_nonneg_left (show w.P.cost y ≤ D from hy) ht')).trans_eq (by ring)
    refine (B.loop_clash l w p D (w.cluster_exact h he t ht') le_rfl fit a b).trans_eq ?_
    rw [StepProfile.cost_scale,max_eq_left ht.1]
    ring

/-- Read emitter projection. -/
def projection : Projection (L.world.loc v) K p where
  plus D x δ t := L.read v _ 0 t ((B.canvas l w p).plus D x δ 0 t)
  ramp := B.ramp l w p

lemma projection_rect (x t) :
    (B.projection l w p).rect D x t = B.paint l w p D x 0 t := by
  change L.read v _ 0 t ((B.canvas l w p).rect D x 0 t) = _
  rw [rect]
  simpa [Decode.read] using B.read l w p D x 0 0 t

lemma projection_digit (d t) :
    (B.projection l w p).plus D 0 (.single q d) t = B.paint l w p D 0 d t := by
  simp only [projection,zero,Stripe.single (laws L K p)]
  rw [← B.loop_zero l w]
  simpa [Decode.read] using! B.read l w p D 0 d 0 t

lemma testing :
    (B.projection l w p).Testing l (series B.jets K w.emb) w.P where
  candidate D J _ _ := B.candidate l w p D J
  ramp_le D J u t := by rw [projection_rect]; exact B.ramp_le ..
  le_ramp D J u t _ h k := by
    rw [projection_rect]
    exact B.le_ramp l w p D J u t h k

lemma precise : (B.projection l w p).Precise w.P q := by
  intro D x d _ h
  obtain ⟨_,_,e,o⟩ := w.pocket h
  refine ⟨_,e,fun t le => ?_⟩
  rw [projection_rect,projection_digit]
  exact B.runs l w p D le_rfl o le

/-- Simultaneous projections and canvases in a loom. -/
def cabinet : Cabinet L v q where
  projection w' p' := B.projection l w' p'
  canvas w' p' := B.canvas l w' p'

lemma sound : (B.cabinet l).Sound l B.jets where
  law w' p' := {
    phase := rfl
    canvasLaw := B.canvas_law l w' p'
    contact := B.contact l w' p'
    testing := B.testing l w' p'
    precise := B.precise l w' p'
    read := by intros; rfl
  }
  under h _ _ e p' := B.under l _ p' _ h e

end Batch
end OAI.NumberTheory.Langlands.WeightMonodromy.Jets

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets

open Fold

/-- Local jet theorem by choosing stamps on the base optics. -/
theorem theorem_of_stamps [EngineRoom] [DeskResults] [BoxBranchAPI] [Stamp.Raw] :
    Results := by
  constructor
  intro _ _ V n gs _ _ L v l q _ ds h
  obtain ⟨B,rfl⟩ := Batch.choose ds h
  exact ⟨B.cabinet l,B.sound l⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets
