module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Symmetry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)


namespace Kit

variable {k : Kit C} (c d : Ctx k.flow)

open Flow (Ports)

lemma reveals_tape (s) (P : Ports) : tape (P := P) (c.reveals s) = 0 := by
  simp [Flow.Ctx.reveals]

lemma reveals_manifest (s) (P : Ports) :
    manifest S K (P := P) (c.reveals s) =
      pull c.symbols (∑ i, pull (proj i) (send (s i) id)) := by
  simp only [Flow.Ctx.reveals, map_sum, manifest_exact, pull_full]
  rfl

private lemma step_chase (s t : ℝ) (h : s ≤ t)
    [Finite Ω] [Nonempty Ω]
    {x : Reel C Ω α} {M r} (m : Reel.Mobile x M r) :
    Reel.Chase (x.placeAt s) ((M (1*(t-s))).placeAt t) (send t id) ((t-s)*r) := by
  have g := (m.chase_right (sub_nonneg.mpr h)).placeAt s
  rw [Reel.placeAt_placeAt,shift_send,sub_add_cancel] at g
  rwa [one_mul]

lemma ready (v) {s s' : c.I → ℝ} (h : s ≤ s') (t) :
    c.Q v s (t + c.reveals s') =
      c.Q v s' t + ∑ i, (s' i - s i) * k.flow.e (c.desk i) := by
  simp only [Q_eq,flow_e]
  choose M m using fun i => (item c i).ready.mobile
  let D (r : ℝ) (i) := (M i (r*(s' i - s i))).placeAt (s' i)
  let line (r : ℝ) := (Reel.pi (D r)).rename c.symbols (.refl _)
  have iso (r) : (line r).Iso (Reel.pi (D r)) c.symbols (.refl _) := Reel.rename_iso ..
  have eq : D 0 = part c s' := by
    funext i
    unfold D part
    rw [zero_mul, (m i).zero]
  refine (k.lab v).pay_move (rig_run c s) (rig_run c s')
    (by rw [rig_base,rig_base]) (reveals_tape c _ _) line ?_ ?_ ?_ ?_ ?_ t
  · unfold line; rw [eq]; rfl
  · exact fun r => (iso r).roll (Reel.Roll.pi (fun i => ((m i).roll _).placeAt _))
  · exact fun r => (iso 0).reaches (iso r)
      (Reel.Reaches.pi (fun i => ((m i).reaches _ _).placeAt _))
  · intro a b r hr
    apply Reel.Blend.rename
    apply Reel.Blend.pi
    intro i
    apply Reel.Blend.place
    rw [add_mul,mul_assoc,mul_assoc r]
    exact (m i).blend hr _ _
  · rw [reveals_manifest]
    exact (rig_iso c s).chase (iso 1)
      (Reel.Chase.pi (fun i => step_chase _ _ (h i) (m i)))

lemma mono (v s) {t u : Test (ports S v) c.Ω} (g : t ≤ u + c.reveals s) :
    c.Q v s t ≤ c.Q v s u := by
  have eq : c.Q v s (u + c.reveals s) = c.Q v s u := by
    simpa using ready c v (s := s) le_rfl u
  rw [← eq,Q_eq,Q_eq]
  exact (k.lab v).pay_mono (rig_run c s) g

lemma rig_blend {s : ℝ → c.I → ℝ}
    (hs : ∀ i, (∀ x, s x i = s 0 i + x) ∨ (∀ x, s x i = s 0 i))
    (a b r : ℝ) :
    Reel.Blend r (rig c (s a)) (rig c (s b)) (rig c (s ((1-r)*a+r*b))) := by
  refine Reel.Blend.rename (Reel.Blend.pi (fun i => ?_)) _ _
  have eq : s ((1-r)*a+r*b) i = (1-r)*s a i + r*s b i := by
    rcases hs i with h|h <;> rw [h,h a,h b] <;> ring
  unfold part
  rw [eq]
  exact (Reel.Blend.refl _ r).placeAt _ _

lemma convex (v) (s : ℝ → c.I → ℝ)
    (hs : ∀ i, (∀ x, s x i = s 0 i + x) ∨ (∀ x, s x i = s 0 i))
    (t u : Test (ports S v) c.Ω) :
    ConvexOn ℝ Set.univ (fun x => c.Q v (s x) (t + u.shift x)) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ p q hp hq e
  simp only [Q_eq, smul_eq_mul]
  rw [eq_sub_of_add_eq e]
  exact (k.lab v).pay_convex (rig_run c _) (rig_run c _) (rig_run c _)
    ⟨hq, by linarith only [e,hp]⟩ (rig_blend c hs a b q)
    (by rw [rig_base,rig_base]) (by rw [rig_base,rig_base]) t u a b

lemma aligned (v) (d : ℝ) (hd : 0 ≤ d) (f : c.Ω → α) :
    c.Q v 0 (.exact d f) ≤ d * c.ent f := by
  rw [Q_exact, ent_eq, ← (rig_ready c).send_price _ hd]
  exact (rig_ready c).up_na (flavor_na v) good_send

lemma flow_laws (k : Kit C) : Flow.Laws k.flow where
  weight_nonneg _ := weight_nonneg
  ht_nonneg d := le_trans (st d.2).ready.ht_nonneg (ht_eq d.2).ge
  empty c v s := by rw [Q_eq, Lab.pay_zero _ (rig_run c s)]
  mono c v s := mono c v s
  prod := prod_add
  reindex := reindex
  ready := ready
  convex := convex
  aligned c v d hd _ f := aligned c v d hd f
  size c _ f := le_trans (ent_eq c f).le ((rig_ready c).size f)

end Kit

namespace Reel
variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {y : ℝ → Reel C Ω α} {T : Config S K α}

lemma Roll.cold_limit (hx : x.Roll) (hy : ∀ r, (y r).Roll)
    (e : ∀ r, 0 ≤ r → Scaled x (y r) r) (v : Flavor K) (hT : T.Good) :
    Tendsto (fun r => (y r).price v (scale r T) / r) atTop (𝓝 (x.price .cold T)) := by
  have lim (b : ℝ) : Tendsto (fun r => (r * x.price .cold T + b)/r)
      atTop (𝓝 (x.price .cold T)) := by
    have t := (tendsto_const_nhds (x := x.price .cold T)).add (tendsto_const_nhds.div_atTop
      (a := b) (tendsto_id (α := ℝ) (x := atTop)))
    rw [add_zero] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [add_div, mul_div_cancel_left₀ _ hr.ne']; rfl
  let b := C.fees.total (x.trial T 0).cfg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lim (-(Fintype.card (Arch K) * b))) (lim b)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := (hy r).lower v (hT.scale hr.le)
    rw [(e r hr.le).fees, (e r hr.le).cold hr.le hx (hy r) hT] at h
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr h) hr.le
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := (hy r).upper v (hT.scale hr.le)
    rw [(e r hr.le).fees, (e r hr.le).cold hr.le hx (hy r) hT] at h
    exact div_le_div_of_nonneg_right h hr.le

lemma Stock.cold_limit (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    Tendsto (fun r => x.price v (Config.scale r T) / r) atTop (𝓝 (x.price .cold T)) :=
  hx.roll.cold_limit (y := fun _ => x) (fun _ => hx.roll) (fun _ => hx.hom.scaled) v hT

end Reel

namespace Kit
variable {k : Kit C} (c : Ctx k.flow)

lemma rig_scaled (s) {r : ℝ} (hr : 0 ≤ r) : Reel.Scaled (rig c s) (rig c (r • s)) r :=
  (rig_iso c s).scaled (rig_iso c _)
    (Reel.Scaled.pi (fun i => ((item c i).ready.hom.scaled hr).placeAt _))

lemma cold_scale (s) (t : Exact c.Ω) {r : ℝ} (hr : 0 ≤ r) :
    c.Q none (r • s) (t.retime (r * ·)) = r * c.Q none s t := by
  rw [Q_cold,Q_cold, manifest_scale _ _ _ hr]
  exact (rig_scaled c s hr).cold hr (rig_run c s).toRoll (rig_run c _).toRoll
    (good_manifest _ _ _)

lemma cold_limit (v : FinPlace K) (s) (t : Exact c.Ω) :
    Tendsto (fun r : ℝ =>
      c.Q (some v) (r • s) (widen (t.retime (r * ·))) / r)
      atTop (𝓝 (c.Q none s t)) := by
  rw [Q_cold]
  have a := (rig_run c s).toRoll
  have b {T} := a.cold_limit (T := T) (fun r => (rig_run c (r • s)).toRoll)
    (fun _ => rig_scaled c s) (flavor (some v))
  have l := (b (good_manifest S K t)).sub (b good_zero)
  rw [a.cold_zero, sub_zero] at l
  apply l.congr'
  filter_upwards [eventually_ge_atTop 0] with r hr
  rw [map_zero, ← sub_div,Q_widen, manifest_scale _ _ _ hr, Reel.up]

end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
