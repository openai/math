module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Extension
public import OAI.NumberTheory.RankCircuits.DeskTheory.Edge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

lemma cons_nonneg {r : ℝ} {s : Clock} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ cons r s :=
  (parts_nonneg _).mpr ⟨hr,hs⟩

namespace Reel

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
variable {T U : Config S K α} {f : α → β}

lemma attach_scripted (x : Reel C Ω α) (hT : T.Good) :
    Scripted x (x.attach T) id := by
  let m (r : ℝ) : Script S K α := ⟨scale r T, r * x.price .cold T, 0⟩
  have p (r s) : Play x (x.attach T) (m r) s (cons r s) := ⟨by simp [m], rfl⟩
  have o (r) (hr : 0 ≤ r) : OpenScript x (x.attach T) (m r) :=
    ⟨hT.scale hr, le_rfl, fun hs => ⟨_, cons_nonneg hr hs, p r _⟩⟩
  refine ⟨rfl, ?_, T, by simpa [m] using o 0 le_rfl⟩
  intro t ht
  obtain ⟨h,g⟩ := (parts_nonneg t).mp ht
  exact ⟨_,o _ h,_,g,by simpa using p t.now t.rest⟩

lemma Stock.attach_ext (hx : x.Stock) (hT : T.Good) :
    Extension x (x.attach T) id :=
  (attach_scripted x hT).extension hx (hx.attach hT)

lemma Stock.residual_ext (hx : x.Stock) (f : α → β) :
    Extension x (x.residual f) id :=
  hx.attach_ext good_send

def itinerary (x : Reel C Ω α) (f : α → β) (T : Config S K α) (a b : ℝ) :
    Script S K α where
  A := scale a (send 1 f) + scale b T
  fee := a * x.H f + b * (x.residual f).price .cold T
  depth := a

lemma flight_play (x : Reel C Ω α) (f : α → β) (T : Config S K α) (a b : ℝ) (s : Clock) :
    Play x (x.flight f T) (x.itinerary f T a b) s (cons b (cons a s)) where
  cfg := by
    rw [flight_shot, Shot.cfg_shift, shift_shift]
    simp [itinerary, residual, add_assoc]
  q := by simp [flight_shot, itinerary, residual, add_assoc, H]

lemma itinerary_open (x : Reel C Ω α) (f : α → β) (hT : T.Good)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    OpenScript x (x.flight f T) (x.itinerary f T a b) where
  pos := ha
  good := (good_send.scale ha).add (hT.scale hb)
  play hs := ⟨_,cons_nonneg hb (cons_nonneg ha hs), flight_play ..⟩

lemma flight_scripted (x : Reel C Ω α) (f : α → β) (hT : T.Good) :
    Scripted x (x.flight f T) f where
  port := rfl
  zero := ⟨send 1 f + T, by simpa [itinerary] using x.itinerary_open f hT le_rfl le_rfl⟩
  cover {t} ht := by
    obtain ⟨hb,h⟩ := (parts_nonneg _).mp ht
    obtain ⟨ha,hs⟩ := (parts_nonneg _).mp h
    exact ⟨_,x.itinerary_open f hT ha hb,_,hs,
      by simpa using x.flight_play f T t.rest.now t.now t.rest.rest⟩

lemma Stock.flight (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    (x.flight f T).Ready := (hx.flight_result hf hT).1

lemma Stock.flight_ext (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    Extension x (x.flight f T) f :=
  (flight_scripted x f hT).extension hx (hx.flight hf hT).toStock

lemma Stock.flight_pot (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    (x.flight f T).pot 0 ≤ (x.residual f).pot T := by
  apply (hx.flight hf hT).roll.pot_mono good_zero
  intro v
  rw [(hx.flight hf hT).roll.cold_zero, sub_zero, hx.flight_base hf hT v]
  exact (hx.residual f).attach_base v hT

lemma Roll.record_free (hx : x.Roll) (v : Flavor K) (hT : T.Good)
    {p : S.Site} (h : ∀ᶠ s in horizon, RD (x.trial T s).cfg p (f ∘ x.port)) :
    x.price v (T + record p f) = x.price v T := by
  apply hx.eq_raw v (hT.add good_record) hT
  filter_upwards [Clock.eventually_ge 0, h] with s hs hd
  have m : Match (x.trial T s).cfg (x.trial (T + record p f) s).cfg := by
    rw [trial_cfg, trial_cfg, map_add, pull_record, ← add_assoc]
    exact hd.cert
  exact m.symm.cost C v (hx.trial_valid (hT.add good_record) hs) (hx.trial_valid hT hs)

lemma Stock.send_zero (hx : x.Stock) (v : Flavor K) (hT : T.Good) (f : α → β) :
    x.price v (send 0 f + T) = x.price v T := by
  rw [add_comm]
  apply hx.roll.record_free v hT
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [Scene.core_zero]
  exact RD.holds ((hx.ported hs).comp f).add

lemma Stock.residual_bound (hx : x.Stock) (v : Flavor K) (f : α → β) (hT : T.Good)
    {d : ℝ} (hd : 0 ≤ d) :
    (x.residual f).price v T ≤ x.price v (send d f + T) - d * x.H f := by
  have h := hx.attach_upper v (good_send (d := 1) (f := f)) hT hd
  rw [scale_send hd, mul_one] at h
  exact h

lemma Stock.residual_price (hx : x.Stock) (v : Flavor K) (f : α → β) (hT : T.Good) :
    (x.residual f).price v T ≤ x.price v T := by
  have h := hx.residual_bound v f hT le_rfl
  rw [hx.send_zero v hT, zero_mul, sub_zero] at h
  exact h

lemma Stock.residual_pot (hx : x.Stock) (f : α → β) :
    (x.residual f).pot 0 ≤ x.pot 0 := by
  apply (hx.residual f).roll.pot_mono good_zero
  intro v
  rw [(hx.residual f).roll.cold_zero, hx.roll.cold_zero, sub_zero, sub_zero]
  exact hx.residual_price v f good_zero

lemma Stock.residual_trivial (hx : x.Stock) (f : α → β) :
    (x.residual f).H f = 0 := by
  refine le_antisymm ?_ ((hx.residual f).roll.H_nonneg _)
  apply (hx.residual_bound .cold f good_send (d := 1) zero_le_one).trans
  rw [one_mul, H, hx.roll.price_match .cold (good_send.add good_send) good_send
    RD.record_self.cert.symm, sub_self]

lemma Ready.residual (hx : x.Ready) (f : α → β) : (x.residual f).Ready :=
  (hx.residual_result f).1

lemma Stock.short_pot (hx : x.Stock) (hf : Function.Surjective f) :
    (x.flight f 0).pot 0 ≤ x.pot 0 :=
  (hx.flight_pot hf good_zero).trans (hx.residual_pot f)

lemma Ready.short_ht (hx : x.Ready) (hf : Function.Surjective f) :
    (hx.flight hf good_zero).ht ≤ hx.ht :=
  sub_le_sub (hx.short_pot hf) ((hx.flight_ext hf good_zero).cap hx _)

/-- Promotion. -/
def promote (x : Reel C Ω α) := x.flight id 0

@[simp] lemma promote_port : x.promote.port = x.port := rfl

lemma Stock.promote (hx : x.Stock) : x.promote.Ready :=
  hx.flight Function.surjective_id good_zero

lemma Stock.promote_e (hx : x.Stock) : x.promote.e = x.e :=
  (hx.flight_result Function.surjective_id good_zero).2

lemma Stock.promote_ext (hx : x.Stock) : x.Extension x.promote id :=
  hx.flight_ext Function.surjective_id good_zero

lemma Stock.promote_bound (hx : x.Stock) (v : Flavor K) (hT : T.Good)
    {d : ℝ} (hd : 0 ≤ d) :
    x.promote.price v T ≤ x.price v (send d id + shift d T) - d * x.e := by
  have h := (itinerary_open x id good_zero hd le_rfl).price (f := id) rfl hx.roll
    (hx.flight Function.surjective_id good_zero).roll v hT
  simp only [itinerary, scale_send hd, mul_one, map_zero, add_zero, pull_id, zero_mul] at h
  exact h

lemma Stock.promote_price (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    x.promote.price v T ≤ x.price v T := by
  have h := hx.promote_bound v hT le_rfl
  rw [shift_zero, hx.send_zero v hT, zero_mul, sub_zero] at h
  exact h

lemma Stock.promote_pot (hx : x.Stock) : x.promote.pot 0 ≤ x.pot 0 :=
  hx.short_pot Function.surjective_id

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
