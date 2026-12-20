module

public import OAI.NumberTheory.ShaAV.SF.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Activation.Route
public import OAI.NumberTheory.ShaFiniteness.Activation.Safe
public import OAI.NumberTheory.ShaFiniteness.Tape.Supported
public import OAI.NumberTheory.ShaFiniteness.Ops.States

/- Modified from ShaFiniteness.Activation.Show; see also credits in ShaFiniteness. -/

/-!
# Showing state flags in the activation slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (x y : c.S.State)

lemma embed : Embed (actSlot c.q).width (c.S.realize c.slot) :=
  c.S.embed_realize c.slot

lemma cut_show (t) : cut (c.showFlag x) t = c.S.realize c.slot (cut x t) :=
  c.embed.toPush.cut_push ..

lemma size_show : size (c.showFlag x) = √((actSlot c.q).width) * size x := by
  apply (sq_eq_sq₀ (size_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (actSlot c.q).width_pos.le]
  exact c.embed.size_push_sq x

lemma dist_sq_show : dist (c.showFlag x) (c.showFlag y) ^ 2 =
    (actSlot c.q).width * dist x y ^ 2 :=
  c.embed.dist_push_sq ..

lemma len_show : len (c.showFlag x) = (actSlot c.q).width * len x :=
  c.embed.len_push ..

lemma pair_show : pair (c.showFlag x) (c.showFlag y) = (actSlot c.q).width * pair x y :=
  c.embed.pair_push ..

lemma show_cadd : c.showFlag (cadd x y) = cadd (c.showFlag x) (c.showFlag y) :=
  c.embed.push_cadd ..

lemma show_zero : c.showFlag 0 = 0 := c.embed.toPush.push_zero

lemma show_shift (r) : c.showFlag (shift x r) = shift (c.showFlag x) r :=
  c.embed.toPush.push_shift ..

lemma show_dil (r) : c.showFlag (dil r x) = dil r (c.showFlag x) :=
  c.embed.toPush.push_dil ..

lemma show_act (g) : c.showFlag (c.S.meter.act g x) =
    c.P.route (fun _ => g) (c.showFlag x) := by
  refine cut_ext fun _ => ?_
  rw [c.P.cut_route, c.cut_show, c.cut_show, Meter.act, cut_gateAct, c.S.action]
  exact c.S.realize_motion ..

variable {x} {b : d.script.Bop} {G : Set Gate}

lemma stable_of_act {f : d.script.R} (hf : f.Rat d.n)
    (hs : f.Supported G) (hi : ∀ g ∈ G, c.S.meter.act g x = x) (t) :
    c.S.tape.Stable f (cut x t : c.S.states).val := by
  refine (c.S.inv _).stable_of_supported hf hs fun g hg => ?_
  have he := congrArg (fun y => cut y t) (hi g hg)
  rw [Meter.act, cut_gateAct, c.S.action] at he
  exact (congrArg Subtype.val he).le

lemma stable_show (hb : b.Rat)
    (hs : ∀ σ, (b σ).Supported G) (hi : ∀ g ∈ G, c.S.meter.act g x = x) (t) :
    (c.P.act b).Stable (cut (c.showFlag x) t) := by
  rw [c.cut_show]
  exact c.S.tie.stable_view_bop _ (c.S.good _) hb fun σ =>
    c.stable_of_act (hb σ) (hs σ) hi t

lemma warp_show (hb : b.Rat) (hs : ∀ σ, (b σ).Supported G)
    (hi : ∀ g ∈ G, c.S.meter.act g x = x) :
    warp (c.P.act b) (c.showFlag x) = c.showFlag x :=
  warp_eq <| c.stable_show hb hs hi

lemma route_show (g : d.script.Br → Gate)
    (hi : ∀ σ, c.S.meter.act (g σ) x = x) :
    c.P.route g (c.showFlag x) = c.showFlag x := by
  apply c.warp_show (G := Set.range g) (d.script.rat_gates _)
  · exact fun σ => (Op.supported_gate _).mono
      (Set.singleton_subset_iff.mpr (Set.mem_range_self σ))
  · rintro _ ⟨σ,rfl⟩; exact hi σ

lemma ch_marker (v) : c.S.meter.Ch c.l.mark.bits (c.marker v) := by
  apply c.S.meter.ch_f _ (c.balanced v)
  intro _ _ h
  exact congrArg (c.tag v) (c.l.mark.dep h)

lemma ch_target (v) : c.S.meter.Ch c.l.mark.bits (c.target v) :=
  (c.ch_marker v).dil _

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
