module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Roll

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

/-- Install one more (slowest) scale. -/
def install (x : Reel C Ω α) (D : ℝ → Shot C α) : Reel C Ω α where
  shot s := x.shot s.rest + Shot.pull x.port (D s.now)
  port := x.port

variable {x y z : Reel C Ω α} {D : ℝ → Shot C α} {s : Clock}

@[simp] lemma install_shot :
    (x.install D).shot s = x.shot s.rest + Shot.pull x.port (D s.now) := rfl
@[simp] lemma install_port : (x.install D).port = x.port := rfl

lemma Ported.install (hx : x.Ported) (D : ℝ → Shot C α) : (x.install D).Ported :=
  fun s hs => (hx ((s.parts_nonneg).mp hs).2).add

lemma Joined.install (j : Joined x y z) {E F : ℝ → Shot C α}
    (h : ∀ a b, 0 ≤ a → 0 ≤ b → (D a).Adv (E b) (F (a+b))) :
    Joined (x.install D) (y.install E) (z.install F) := by
  refine ⟨j.left,j.right,?_⟩
  intro s t hs ht
  rw [parts_nonneg] at hs ht
  simp only [install_shot,now_add,rest_add,j.left,j.right]
  exact (j.adv hs.2 ht.2).add ((h _ _ hs.1 ht.1).pull _)

lemma Scaled.install {r : ℝ} (j : Scaled x y r) {E : ℝ → Shot C α}
    (h : ∀ a, 0 ≤ a → E (r*a) = Shot.scale r (D a)) :
    Scaled (x.install D) (y.install E) r := by
  refine ⟨j.port,?_⟩
  intro s hs
  rw [parts_nonneg] at hs
  rw [install_shot,install_shot,now_smul,rest_smul,j.port,j.eq hs.2,
    h _ hs.1, Shot.pull_scale,map_add]

variable [Finite Ω] [Nonempty Ω]

lemma install_bill (v : Flavor K) (T : Config S K α) :
    ((x.install D).trial T s).bill v =
      (x.trial ((D s.now).cfg + T) s.rest).bill v - (D s.now).q := by
  simp [Shot.bill,add_assoc,sub_add_eq_sub_sub]

lemma Roll.install_pulse (hx : x.Roll)
    (hg : ∀ t, 0 ≤ t → (D t).cfg.Good)
    (hd : ∀ᶠ t in atTop, x.price .cold (D t).cfg = (D t).q) :
    (x.install D).Pulse where
  light := .step fun t => hx.light.map (fun u => u + Shot.pull x.port (D t))
  valid := by
    intro s hs
    rw [parts_nonneg] at hs
    exact (hx.valid hs.2).add ((good_pull _).mpr (hg _ hs.1))
  capture a := by
    refine tendsto_cons (g := fun _ => 0) ?_ tendsto_const_nhds
    apply Eventually.filter_mono slow_le
    have h := (tendsto_atTop_add_const_right atTop (-a.now) tendsto_id).eventually hd
    simp only [id_eq, ← sub_eq_add_neg] at h
    filter_upwards [h,eventually_ge_atTop a.now] with t ht tt
    have m := hx.tendsto_sub .cold (hg _ (sub_nonneg.mpr tt)) a.rest
    rw [ht] at m
    have n := m.sub_const (D (t-a.now)).q
    rw [sub_self] at n
    exact n.congr (fun s => by
      rw [← trial_zero (x := x.install D), install_bill, add_zero,
        now_sub,rest_sub,now_cons,rest_cons])

def tariff (x : Reel C Ω α) (T : Config S K α) : Shot C α :=
  ⟨T,x.price .cold T⟩

/-- Attach a test and pay its asymptotic cold price. -/
def attach (x : Reel C Ω α) (T : Config S K α) : Reel C Ω α :=
  x.install (fun t => Shot.scale t (x.tariff T))

variable {T U : Config S K α}

lemma attach_shot :
    (x.attach T).shot s =
      x.shot s.rest + Shot.pull x.port (Shot.scale s.now (x.tariff T)) := rfl

@[simp] lemma attach_cfg :
    ((x.attach T).shot s).cfg =
      (x.shot s.rest).cfg + pull x.port (scale s.now T) := rfl

@[simp] lemma attach_q :
    ((x.attach T).shot s).q = (x.shot s.rest).q + s.now * x.price .cold T := rfl

@[simp] lemma attach_port : (x.attach T).port = x.port := rfl

lemma Stock.attach (hx : x.Stock) (hT : T.Good) : (x.attach T).Stock where
  toPulse := hx.roll.install_pulse (fun _ ht => hT.scale ht)
    ((eventually_ge_atTop 0).mono fun _ ht => hx.scale hT ht)
  onto := hx.onto
  ported := hx.ported.install _
  joined := hx.joined.install fun _ _ ha hb => Shot.Adv.along _ ha hb
  hom := fun _ hr _ hs =>
    ((hx.hom.scaled hr).install (D := fun t => Shot.scale t (x.tariff T))
      (fun _ ht => (Shot.scale_scale hr ht).symm)).eq hs

lemma attach_bill (v : Flavor K) (T U : Config S K α) (t : ℝ) (s : Clock) :
    ((x.attach T).trial U (cons t s)).bill v =
      (x.trial (scale t T + U) s).bill v - t * x.price .cold T :=
  install_bill ..

namespace Stock

lemma attach_upper (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {t : ℝ} (ht : 0 ≤ t) :
    (x.attach T).price v U ≤
      x.price v (Config.scale t T + U) - t * x.price .cold T := by
  apply ge_of_tendsto ((hx.roll.tendsto v ((hT.scale ht).add hU)).sub_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← attach_bill]
  exact (hx.attach hT).roll.price_le v hU ((parts_nonneg _).mpr ⟨ht,hs⟩)

lemma attach_tendsto (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good) :
    Tendsto (fun t => x.price v (Config.scale t T + U) - t * x.price .cold T)
      atTop (𝓝 ((x.attach T).price v U)) := by
  refine tendsto_order.mpr ⟨fun b hb => (eventually_ge_atTop 0).mono fun _ ht =>
    hb.trans_le (hx.attach_upper v hT hU ht), fun b hb => ?_⟩
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge 0).and
    (((hx.attach hT).roll.tendsto v hU).eventually (gt_mem_nhds hb))).exists
  rw [parts_nonneg] at hs
  rw [← cons_eta s,attach_bill] at hs'
  have g := (hT.scale hs.1).add hU
  have a := (sub_le_sub_right (hx.roll.price_le v g hs.2) _).trans_lt hs'
  filter_upwards [eventually_ge_atTop s.now] with t ht
  have hp := sub_nonneg.mpr ht
  have k := hx.price_push v g ((hT.scale hp).add (good_collapse U))
    ((Push.along T hs.1 hp).add (Push.stationary U))
  rw [add_sub_cancel, hx.roll.collapse hx.ported (hT.scale hp), hx.scale hT hp, sub_mul] at k
  linarith only [a,k]

lemma attach_base (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    (x.attach T).price v 0 ≤ x.price v T - x.price .cold T := by
  simpa using hx.attach_upper v hT good_zero zero_le_one

end Stock
end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
