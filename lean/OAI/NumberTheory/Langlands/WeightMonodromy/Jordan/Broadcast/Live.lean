module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast.Play

/-!
# Two-scale synchronization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast

open Label Filter

set_option autoImplicit false

variable {G E : Type} [Group G] [Field E] [NumberField E]
variable {S : Script G E} {a : ℤ} {r : ℝ} {k : ℕ} {b : Base}
variable {K : Net S a r k b}

namespace Feed

variable {s : FieldAt b} {t i : ℕ} (F : Feed K s t i)
variable {D : ℕ}
variable {n slots : ℕ} {cap : ℝ} {c : Calendar} (hc : c.Valid D t n slots a r K.H cap)
  (p : Slice K)
variable {u : FieldAt b} {t' i' : ℕ} (U : Feed K u t' i') {c' : Calendar}
  {l' : ℕ} {m : ℝ} (h' : c'.Valid D t' n l' a r K.H m)
  (le : s.K ≤ u.K) (co : ∀ g, GField.res le (U.f g) = F.f g)

include co

theorem twin (hp : b.Full p.keys) (d : ℕ)
    (gap : (c'.slot 0 : ℤ) - c.slot 0 = a * d) :
    Show.Twin S d ((F.plan D).link (U.plan D) le)
      (F.air hc p) (U.air h' (p.spin d)) where
  low g := by
    let f (x : (U.plan D).L g) : (F.plan D).L g := ⟨GField.res le x.val, by
      obtain ⟨v,ev⟩ := U.lift_low g x
      rw [← ev,co,F.res,← U.res,ev]
      exact x.property⟩
    refine ⟨f, ⟨rfl,fun _ ↦ rfl⟩, fun x v e ↦ ?_⟩
    change F.f v = _
    rw [← co,e]
  late := by
    let x := slot h' (p.spin d) none 0
    let y := slot hc p none 0
    have kx : x.p.keys = (p.spin d).keys := start h' (p.spin d) none
    have ky : y.p.keys = p.keys := start hc p none
    let z := S.w^(-(d : ℤ))
    have keys (g) : g ∈ x.p.keys ↔ K.c z * g ∈ y.p.keys := by
      rw [kx,ky,← p.mem_spin d (K.c z * g)]
      rw [show z = (S.w^(d:ℤ))⁻¹ by exact zpow_neg .., map_inv,mul_inv_cancel_left]
    obtain ⟨f,hf,h⟩ := U.transport F x.p y.p _ co z (fun _ ↦ K.stable _) keys
    refine ⟨f,⟨?_,?_,F.f z,?_,by rw [F.res]; exact keys,hf⟩,?_⟩
    · change b.Full x.p.keys
      rw [kx]
      exact p.full_spin hp _
    · change b.Full y.p.keys
      rwa [ky]
    · change Shifts s (c'.slot 0) (c.slot 0) _
      unfold Shifts
      rw [← neg_sub (c'.slot 0 : ℤ),gap,← mul_neg]
      exact F.shifts _
    · rw [← zpow_natCast,← zpow_neg]
      exact h

end Feed

variable {full : Prop} {perm : Permit}

theorem Feedstock.live (stock : Feedstock S a r full) (label : Admits perm) :
    S.Live perm := by
  intro slots k C
  obtain ⟨b,K,-,sup⟩ := stock k C
  obtain ⟨D,-,adm⟩ := label
  obtain ⟨N,hN⟩ := adm b K.valid
  filter_upwards [eventually_ge_atTop N, sup, calendars K.rate K.nn a D slots]
    with n hn hsup cal
  obtain ⟨s,u,F,U,le,res,-⟩ := hsup
  obtain ⟨c,hc,-⟩ := cal
  exact ⟨_,_,_,
    hN n hn s u F.valid U.valid le res _ _ (F.plan_valid D) (U.plan_valid D),
    _,F.plays hc (.one K 1)⟩

theorem Feedstock.liveTwo (stock : Feedstock S a r full) (label : Admits perm)
    (ha : 0 < a) (hf : full) : S.LiveTwo perm := by
  obtain ⟨D,-,adm⟩ := label
  refine ⟨2*D, fun slots k C ↦ ?_⟩
  obtain ⟨b,K,sur,sup⟩ := stock k C
  obtain ⟨p,hp⟩ := Slice.full (sur hf)
  obtain ⟨N,hN⟩ := adm b K.valid
  rw [K.speed]
  filter_upwards [eventually_ge_atTop N, sup, calendars K.rate K.nn a D slots]
    with n hn hsup cal
  obtain ⟨s,u,F,U,le,res,co⟩ := hsup
  obtain ⟨c,hc,h⟩ := cal
  obtain ⟨c',h',gap⟩ := h ha
  exact ⟨_,_,_,
    hN n hn s u F.valid U.valid le res _ _ (F.plan_valid D) (U.plan_valid D),
    _,_,F.plays hc p,U.plays h' _,F.twin hc p U h' le co hp _ gap⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast
