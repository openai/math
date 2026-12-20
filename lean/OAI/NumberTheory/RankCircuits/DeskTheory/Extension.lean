module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Capital

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config S K α}

/-- One desk extends another: joint entropy decreases, budget increases.
Both comparisons allow independent spectators. -/
structure Extension (x : Reel C Ω α) (y : Reel C Ω' β) (f : α → β) : Prop where
  onto : Function.Surjective f
  dom {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] {z : Reel C Ω₁ γ} (hz : z.Ready)
    {A : Type} (g : β × γ → A) :
      (y.prod z).H g ≤ (x.prod z).H (g ∘ Prod.map f id)
  mono {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] {z : Reel C Ω₁ γ} (hz : z.Ready) :
    (x.prod z).budget ≤ (y.prod z).budget

variable {f : α → β}

lemma Extension.trans {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω'']
    {z : Reel C Ω'' γ} {g : β → γ} (h : x.Extension y f) (k : y.Extension z g) :
    x.Extension z (g ∘ f) where
  onto := k.onto.comp h.onto
  dom hz _ r := (k.dom hz r).trans (h.dom hz _)
  mono hz := (h.mono hz).trans (k.mono hz)

lemma Extension.cap (h : x.Extension y f) (hx : x.Ready) (hy : y.Ready) :
    hx.cap ≤ hy.cap := hx.cap_mono hy (fun _ hz => h.mono hz)

lemma Extension.H (h : x.Extension y f) (hx : x.Roll) (hy : y.Roll)
    {A : Type} (g : β → A) : y.H g ≤ x.H (g ∘ f) := by
  rw [← (prod_unit_iso x).H hx (g ∘ f), ← (prod_unit_iso y).H hy g]
  exact h.dom ready_unit _

/-- Trial with independent clocks in a product. -/
def duet (x : Reel C Ω α) (y : Reel C Ω' β) (T : Config S K (α × β)) (s t : Clock) :=
  (x.prod y).test T ((x.shot s).prod (y.shot t))

omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
lemma duet_diag (T : Config S K (α × β)) (s) : x.duet y T s s = (x.prod y).trial T s := rfl

lemma Pulse.duet_valid (hx : x.Pulse) (hy : y.Pulse)
    {T : Config S K (α × β)} (hT : T.Good) {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (x.duet y T s t).cfg.Valid :=
  ((hx.valid hs).prod (hy.valid ht)).add ((good_pull _).mpr hT)

lemma Roll.price_duet (hx : x.Roll) (hy : y.Roll) (v : Flavor K)
    {T : Config S K (α × β)} (hT : T.Good) {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (x.prod y).price v T ≤ (x.duet y T s t).bill v :=
  (hx.prod hy).price_quote ((hx.quote hs).prod (hy.quote ht)) v hT

/-- Generic budget comparison by approximating each test's profile
up to additive constants. -/
lemma Roll.budget_le_of (hx : x.Roll) (hy : y.Roll)
    (h : ∀ U : Config S K β, U.Good → ∀ t : Clock, 0 ≤ t →
      ∃ (T : Config S K α) (b : ℝ), T.Good ∧
        ∀ v, y.price v U ≤ x.price v T - b ∧
          x.price v T - b ≤ (y.trial U t).bill v) :
    x.budget ≤ y.budget := by
  refine le_budget fun U hU => le_pot fun s => ?_
  have : Nonempty (Config S K α) := ⟨0⟩
  choose! T b good sand using h U hU
  have tend (v : Flavor K) :
      Tendsto (fun t => x.price v (T t) - b t) horizon (𝓝 (y.price v U)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy.tendsto v hU)
      ((Clock.eventually_ge 0).mono fun t ht => (sand t ht v).1)
      ((Clock.eventually_ge 0).mono fun t ht => (sand t ht v).2)
  apply ge_of_tendsto (tendsto_flux (P := fun t v => x.profile (T t) v - b t) tend s)
  filter_upwards [Clock.eventually_ge 0] with t ht
  rw [flux_sub_const]
  exact (hx.budget_le (good t ht)).trans (hx.pot_le (good t ht) s)

section Scripts


variable {y : Reel C Ω β}

/-- Description of upper shot in terms of lower shot. -/
structure Script (S : Scene) (K : Type) [Field K] (α : Type) where
  A : Config S K α
  fee : ℝ
  depth : ℝ

structure Play (x : Reel C Ω α) (y : Reel C Ω β) (m : Script S K α) (s t : Clock) : Prop where
  cfg : shift m.depth (y.shot t).cfg = (x.shot s).cfg + pull x.port m.A
  q : (y.shot t).q = (x.shot s).q + m.fee

structure OpenScript (x : Reel C Ω α) (y : Reel C Ω β) (m : Script S K α) : Prop where
  good : m.A.Good
  pos : 0 ≤ m.depth
  play {s : Clock} : 0 ≤ s → ∃ t, 0 ≤ t ∧ Play x y m s t

/-- Upper shots are lower shots with scripts played, including a zero script. -/
structure Scripted (x : Reel C Ω α) (y : Reel C Ω β) (f : α → β) : Prop where
  port : y.port = f ∘ x.port
  cover {t : Clock} : 0 ≤ t → ∃ m, OpenScript x y m ∧ ∃ s, 0 ≤ s ∧ Play x y m s t
  zero : ∃ A, OpenScript x y ⟨scale 0 A,0,0⟩

variable {m : Script S K α} {γ : Type} {z : Reel C Ω' γ} {s t : Clock}

def Script.augment (m : Script S K α) (f : α → β) (T : Config S K (β × γ)) :=
  pull Prod.fst m.A + pull (Prod.map f (id (α := γ))) (shift m.depth T)

omit [Finite Ω] [Nonempty Ω] in
lemma OpenScript.good_aug (hm : OpenScript x y m)
    (f : α → β) {T : Config S K (β × γ)} (hT : T.Good) : (m.augment f T).Good := by
  simp [Script.augment, hm.good, hT]


lemma Play.bill (p : Play x y m s t) (port : y.port = f ∘ x.port)
    (hy : y.Pulse) (ht : 0 ≤ t) (v : Flavor K) {T : Config S K β} (hT : T.Good) :
    (y.trial T t).bill v =
      (x.trial (m.A + pull f (shift m.depth T)) s).bill v - m.fee := by
  unfold Shot.bill
  rw [← C.shift v (hy.trial_valid hT ht) m.depth]
  simp only [trial_cfg, trial_q, map_add, ← pull_shift, p.cfg, port, pull_pull,
    add_assoc, p.q, sub_add_eq_sub_sub]

lemma OpenScript.price (hm : OpenScript x y m) (port : y.port = f ∘ x.port)
    (hx : x.Roll) (hy : y.Roll) (v : Flavor K) {T : Config S K β} (hT : T.Good) :
    y.price v T ≤ x.price v (m.A + pull f (shift m.depth T)) - m.fee := by
  have g : (m.A + pull f (shift m.depth T)).Good := by simp [hm.good,hT]
  apply ge_of_tendsto ((hx.tendsto v g).sub_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  obtain ⟨t,ht,p⟩ := hm.play hs
  exact (hy.price_le v hT ht).trans (p.bill port hy.toPulse ht v hT).le

variable {T : Config S K (β × γ)}

lemma Play.bill_duet (p : Play x y m s t) (port : y.port = f ∘ x.port)
    (hy : y.Pulse) (hz : z.Pulse) (ht : 0 ≤ t) {r : Clock} (hr : 0 ≤ r)
    (v : Flavor K) (hT : T.Good) :
    (y.duet z T t r).bill v =
      (x.duet (z.placeAt m.depth) (m.augment f T) s r).bill v - m.fee := by
  have cfg : shift m.depth (y.duet z T t r).cfg =
      (x.duet (z.placeAt m.depth) (m.augment f T) s r).cfg := by
    simp only [duet, test, Shot.cfg_prod, Config.prod, prod_port, placeAt_port, placeAt_shot,
      Shot.cfg_shift, Script.augment, map_add, ← pull_shift, port, p.cfg, pull_pull]
    rw [add_assoc, add_assoc, add_assoc, add_left_comm (pull _ m.A)]
    rfl
  unfold Shot.bill
  rw [← C.shift v (hy.duet_valid hz hT ht hr) m.depth, cfg]
  simp only [duet, test, Shot.q_prod, placeAt_shot, Shot.q_shift, p.q]
  ring

lemma OpenScript.le_duet (hm : OpenScript x y m) (port : y.port = f ∘ x.port)
    (hx : x.Roll) (hy : y.Roll) (hz : z.Roll) (v : Flavor K) (hT : T.Good) :
    (y.prod z).price v T ≤
      (x.prod (z.placeAt m.depth)).price v (m.augment f T) - m.fee := by
  apply ge_of_tendsto
    (((hx.prod (hz.placeAt _)).tendsto v (hm.good_aug f hT)).sub_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  obtain ⟨t,ht,p⟩ := hm.play hs
  rw [← duet_diag, ← p.bill_duet port hy.toPulse hz.toPulse ht hs v hT]
  exact hy.price_duet hz v hT ht hs

lemma Scripted.budget (h : Scripted x y f)
    (hx : x.Roll) (hy : y.Roll) (hz : z.Ready) :
    (x.prod z).budget ≤ (y.prod z).budget := by
  apply (hx.prod hz.roll).budget_le_of (hy.prod hz.roll)
  intro T hT t ht
  obtain ⟨m,hm,s,hs,p⟩ := h.cover ht
  refine ⟨send m.depth Prod.snd + m.augment f T, m.depth*z.e + m.fee,
    good_send.add (hm.good_aug f hT), fun v => ?_⟩
  rw [hx.move_snd hz hm.pos v (hm.good_aug f hT), sub_add_eq_sub_sub, add_sub_cancel_right]
  refine ⟨hm.le_duet h.port hx hy hz.roll v hT, ?_⟩
  rw [← duet_diag, p.bill_duet h.port hy.toPulse hz.toPulse ht ht v hT]
  exact sub_le_sub
    (hx.price_duet (hz.roll.placeAt _) v (hm.good_aug f hT) hs ht) le_rfl

lemma Scripted.cold (h : Scripted x y f)
    (hx : x.Stock) (hy : y.Stock) (hz : z.Stock) (hT : T.Good) :
    (y.prod z).price .cold T ≤ (x.prod z).price .cold (pull (Prod.map f id) T) := by
  obtain ⟨A,hm⟩ := h.zero
  apply (hm.le_duet h.port hx.roll hy.roll hz.roll .cold hT).trans
  simp only [Script.augment, placeAt_zero, pull_scale, shift_zero, sub_zero]
  rw [add_comm, (hx.prod hz).roll.collapse (hx.prod hz).ported ((good_pull _).mpr hT)]

lemma Scripted.extension (h : Scripted x y f)
    (hx : x.Stock) (hy : y.Stock) : x.Extension y f where
  onto b := by
    obtain ⟨i,hi⟩ := hy.onto b
    rw [h.port] at hi
    exact ⟨_,hi⟩
  dom hz _ g := by
    unfold H
    rw [← pull_send]
    exact h.cold hx hy hz.toStock good_send
  mono hz := h.budget hx.roll hy.roll hz

end Scripts
end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
