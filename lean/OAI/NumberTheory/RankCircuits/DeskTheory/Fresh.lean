module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Support

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

/-- Fresh raw stock. -/
def germ (C : Costs S K) (α : Type) : Reel C α α :=
  ⟨fun _ => ⟨send 0 id, 0⟩, id⟩

@[simp] lemma germ_cfg (s) : ((germ C α).shot s).cfg = send 0 id := rfl
@[simp] lemma germ_q (s) : ((germ C α).shot s).q = 0 := rfl
@[simp] lemma germ_port : (germ C α).port = id := rfl

variable [Finite α] [Nonempty α]

lemma cost_full (C : Costs S K) (v : Flavor K) (p : S.Site) :
    C.cost v (record p (@id α)) = 0 := by
  have h := C.pair v α (Scene.Step.refl p)
  rwa [C.free v valid_id holds_record, zero_mul] at h

lemma germ_bill (s) (v : Flavor K) : ((germ C α).shot s).bill v = 0 := by
  rw [Shot.bill, germ_cfg, germ_q, sub_zero]
  exact cost_full ..

lemma germ_stock : (germ C α).Stock where
  light := Light.const _
  valid _ := valid_id
  capture _ := by simp [germ_bill]
  onto := Function.surjective_id
  ported := fun _ _ => holds_record
  joined := ⟨rfl,rfl,fun _ _ => ⟨by
    simp only [germ_cfg]
    simpa only [add_zero] using Push.core (S := S) (K := K) (@id α) 0 0, by simp⟩⟩
  hom := by
    intro r hr s hs
    ext1
    · rw [germ_cfg, Shot.cfg_scale, germ_cfg, scale_send hr, mul_zero]
    · simp

lemma germ_price (v : Flavor K) {T : Config S K α} (hT : T.Good) :
    (germ C α).price v T = C.cost v (send 0 id + T) := by
  refine tendsto_nhds_unique (germ_stock.roll.tendsto v hT) ?_
  simp [Shot.bill]

lemma germ_base (v : Flavor K) : (germ C α).price v 0 = 0 := by
  rw [germ_price v good_zero,add_zero]
  exact cost_full ..

lemma germ_e : (germ C α).e = Real.log (Nat.card α) := by
  have step : Scene.Step (S.core 0) (S.core 1) 1 := by
    simpa using Scene.Step.core (S := S) 0 1
  rw [e,H,germ_price _ good_send,C.pair _ α step,one_mul]

def fresh (C : Costs S K) (α : Type) [Finite α] [Nonempty α] := (germ C α).promote

lemma fresh_ready : (fresh C α).Ready := germ_stock.promote

lemma fresh_e : (fresh C α).e = Real.log (Nat.card α) :=
  germ_stock.promote_e.trans germ_e

lemma fresh_ht : (fresh_ready (C := C) (α := α)).ht = 0 := by
  refine le_antisymm (sub_nonpos.mpr ?_) fresh_ready.ht_nonneg
  apply germ_stock.promote_pot.trans
  apply le_trans _ fresh_ready.cap_nonneg
  simp [pot,flux,profile,germ_base]

lemma fresh_bound (v : Flavor K) {T : Config S K α} (hT : T.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (fresh C α).price v T ≤ C.cost v (send 0 id + send (-s) id + T)
      - s * Real.log (Nat.card α) := by
  apply (germ_stock.promote_bound v hT hs).trans
  rw [germ_price v (good_send.add ((good_shift s).mpr hT)), germ_e]
  have g : (send 0 id + send (-s) id + T).Valid :=
    (valid_id.add good_send).add hT
  rw [← C.shift v g s, map_add, map_add, shift_send, shift_send, neg_add_cancel,
    zero_add, add_comm (send s id) (send 0 id), add_assoc]

variable {I : Type} [Fintype I]

def array (S : Scene) (b : I → Band) (f : I → α → 𝓞 K) : Config S K α :=
  ∑ i, mask (b i) (f i) 0 1

variable {b : I → Band} {f : I → α → 𝓞 K}

omit [NumberField K] [Finite α] [Nonempty α] in
lemma good_array : (array S b f).Good := by simp [array]

def mark (C : Costs S K) (b : I → Band) (f : I → α → 𝓞 K) :=
  (fresh C α).upgrade (array S b f)

lemma mark_ready : (mark C b f).Ready := fresh_ready.upgrade good_array

lemma mark_bound (v : Flavor K) {T : Config S K α} (hT : T.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (mark C b f).price v T ≤ C.cost v (cluster S b f s + T)
      - s * (Real.log (Nat.card α) + (fresh C α).price .cold (array S b f)) := by
  apply (fresh_ready.upgrade_base v good_array hT hs).trans
  rw [mul_add, sub_add_eq_sub_sub]
  apply sub_le_sub _ le_rfl
  apply (fresh_bound v ((good_array.scale hs).add hT) hs).trans
  simp [array, cluster, send, add_assoc]

lemma mark_cert
    (rate : (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f))
    {w : Arch K} {d : ℝ} (hd : 0 < d) {g : α → β} (c : Cert b f g w d) :
    (mark C b f).price (.arch w) (send d g) ≤ d * rangeLog g + c.bound := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s,h,hs⟩ := ((C.cert hd c hε).and (eventually_ge_atTop 0)).exists
  apply (mark_bound _ good_send hs).trans
  rw [sub_le_iff_le_add, add_comm _ (s*_)]
  apply h.trans
  rw [add_assoc, add_assoc, add_assoc (d*_)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl rate) hs) le_rfl

lemma mark_ticket
    (rate : (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f))
    {U : Arch K → Type} (r : ∀ w, α → U w) (d : Arch K → ℝ) (hd : ∀ w, 0 < d w)
    (c : ∀ w, Cert b f (r w) w (d w)) :
    (mark_ready (C := C) (b := b) (f := f)).liquid (fun w => send (d w) (r w)) ≤
      wt K * ∑ w, (d w * rangeLog (r w) + (c w).bound) :=
  mark_ready.liquid_bound _ (fun w => mark_cert rate (hd w) (c w))

end Reel

lemma rangeLog_comp (f : α → β) {g : Ω → α} (hg : Function.Surjective g) :
    rangeLog (f ∘ g) = rangeLog f := by
  unfold rangeLog
  rw [Set.range_comp,hg.range_eq,Set.image_univ]

lemma Reel.Stock.size [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} (hx : x.Stock) (f : α → β) :
    x.H f ≤ rangeLog f := by
  rw [H, ← zero_add (rangeLog f), ← hx.roll.cold_zero]
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ good_send)
    ((hx.roll.tendsto_base _).add_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  have p := C.move .cold (Scene.Step.core 0 1)
    ((hx.valid hs).record (f := f ∘ x.port))
  rw [rangeLog_comp f hx.onto, Scene.core_zero, C.free _ (hx.valid hs) ((hx.ported hs).comp f)] at p
  rw [Shot.bill, trial_cfg, pull_send, trial_q, Shot.bill, sub_add_eq_add_sub]
  exact sub_le_sub (by simpa using p) le_rfl

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
