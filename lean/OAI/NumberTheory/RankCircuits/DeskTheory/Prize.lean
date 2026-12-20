module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Plant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx Request)

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}

lemma factor_pos (b : Band) {k : ℝ} (hk : 1 < k) : 0 < factor b k :=
  add_pos b.pos' (div_pos (half_pos (sub_pos.mpr b.lt)) (sub_pos.mpr hk))

omit [NumberField K] in
lemma prize_shape (b : Band) (f : α → 𝓞 K) {k r : ℝ} (hk : 1 < k) (hr : 0 < r) :
    ∃ s > 0,
      let z : Sensor K α := ⟨b,f,r,s⟩
      0 ∈ Set.Ioo z.minus z.plus ∧
      (expand b k hk).a ≤ z.lo 0 ∧ z.hi 0 ≤ (expand b k hk).b ∧
      ∀ t, z.tent 0 t ≤ factor b k * r := by
  let u := r/(k-1)
  have up := div_pos hr (sub_pos.mpr hk)
  have kp := zero_lt_one.trans hk
  let s := r+u
  have sk : s = k*u := by
    dsimp [s,u]
    field_simp [(sub_pos.mpr hk).ne']
    ring
  have sp : 0 < s := add_pos hr up
  have plus := add_pos hr sp
  have minus : r-s = -u := by unfold s; ring
  refine ⟨s,sp,?_⟩
  dsimp [Sensor.minus,Sensor.plus, Sensor.lo,Sensor.hi,expand,Sensor.tent]
  rw [minus]
  simp only [sub_zero,zero_sub,neg_neg]
  refine ⟨⟨neg_lt_zero.mpr up, plus⟩, (div_le_div_iff₀ kp plus).mpr ?_,
    (div_le_iff₀ up).mpr ?_, ?_⟩
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ b.pos.le
    linarith [mul_lt_mul_of_pos_left hk hr]
  · rw [sk,mul_assoc]
  · intro t
    rw [show factor b k * r = b.b*r + (b.b-b.a)/2 * u by unfold factor u; ring]
    rw [min_le_iff]
    rcases le_total t ((b.a+b.b)/2) with h|h
    · left
      have := mul_le_mul_of_nonneg_left h plus.le
      dsimp [s] at *
      linarith
    · right
      have := mul_le_mul_of_nonneg_left h up.le
      dsimp [s,u] at *
      linarith

def zone {L : Type} (w : Word S L α) (F : Frame S) (b : Band) :=
  w.cut F (F.slab b) (F.slab_cell b)

lemma zone_mono {L : Type} [NormedField L] {N : Word S L α → ℝ}
    (h : Realizable.{1} N) (w : Word S L α) (F : Frame S)
    {i j : Band} (sub : i ⊆ j) :
    N (zone w F i) ≤ N (zone w F j) := by
  obtain ⟨M,x,hx⟩ := h
  have sub' : F.slab i ⊆ F.slab j := fun _ m => sub m
  rw [← hx, ← hx,zone,zone,Model.Symbol.eval, Model.Symbol.eval]
  simpa [M.act.inter F (F.slab_cell i) (F.slab_cell j), Set.inter_eq_left.mpr sub'] using
    M.contraction F (F.slab_cell i) (M.act.e F (F.slab j) (x.eval w))

namespace Reel

variable {A : Arena C v.2} {w : World S v.1 α} {f : α → 𝓞 K}

lemma Stock.swap (hx : x.Stock) (hw : x.Watches A w)
    {b : Band} {k r : ℝ} (hk : 1 < k) (hr : 0 < r)
    (F : Frame S)
    (pay : w.N (zone (.leaf fun i => v.2 (f i)) F (expand b k hk)) <
      Real.exp (-(factor b k*r))) :
    ∃ s > 0, x.price (.fin v) (mask b f r s) ≤ x.price (.fin v) 0 := by
  obtain ⟨s,sp,mid,lo,hi,tent⟩ := prize_shape b (f ∘ x.port) hk hr
  let z : Sensor K Ω := ⟨b,f ∘ x.port,r,s⟩
  refine ⟨s,sp, hx.roll.compare_raw _ (good_mask.mpr sp.le) good_zero ?_⟩
  filter_upwards [hw.exposed,(hw.atWord _).eventually (gt_mem_nhds pay)]
    with t ht lim
  rw [trial_cfg,trial_cfg,pull_mask,map_zero,add_zero]
  have val : (x.shot t).cfg.Valid := ht.valid.1
  rw [← A.base (val.add (good_mask.mpr sp.le)), ← A.base val]
  refine (A.add_sensor ht.valid z mid (ht.held.comp f) F ?_).le
  intro i l h a bound
  have sub : i ⊆ expand b k hk := Band.subset_iff.mpr ⟨lo.trans l,h.trans hi⟩
  obtain ⟨q,hq⟩ := Set.nonempty_Ioo.mpr i.lt
  have lower := (bound q hq).trans (tent q)
  have save := (zone_mono (ht.realizable A) _ _ sub).trans
    (lim.le.trans (Real.exp_le_exp.mpr (neg_le_neg lower)))
  rw [Session.signal,Function.comp_apply,zone,Word.map,Word.map] at save
  exact save

variable (b : Band) (f : α → 𝓞 K)

lemma Ready.mask_pay (hx : x.Ready) (v : Flavor K) {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    (x.upgrade (mask b f 0 1)).price v 0 + r * x.loss (mask b f 0 1) ≤
      x.price v (mask b f r s) := by
  have g : (mask (S := S) b f 0 1).Good := good_mask.mpr zero_le_one
  have h := hx.support v g good_zero hs r
  rw [add_zero, scale_mask,mul_one,mul_zero,shift_mask,zero_add] at h
  exact (le_sub_iff_add_le.mp h).trans (sub_le_self _ (mul_nonneg hs (hx.roll.nonneg g)))

lemma Ready.reward_pos (hx : x.Ready) (hw : x.Watches A w)
    {k r : ℝ} (hk : 1 < k) (hr : 0 < r) (F : Frame S)
    (pay : w.N (zone (.leaf fun i => v.2 (f i)) F (expand b k hk)) ≤
      Real.exp (-(factor b k*r))) :
    (x.upgrade (mask b f 0 1)).price (.fin v) 0 + r * x.loss (mask b f 0 1) ≤
      x.price (.fin v) 0 := by
  have lim : Tendsto (fun r => r) (𝓝[<] r) (𝓝 r) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  apply le_of_tendsto ((lim.mul_const _).const_add _)
  filter_upwards [Ioo_mem_nhdsLT hr] with u hu
  obtain ⟨s,hs,g⟩ := hx.swap hw hk hu.1 F (pay.trans_lt (Real.exp_lt_exp.mpr
    (neg_lt_neg (mul_lt_mul_of_pos_left hu.2 (factor_pos b hk)) )))
  exact (hx.mask_pay b f _ hs.le u).trans g

lemma Ready.arch_discount (hx : x.Ready) (σ : Arch K)
    {h d : ℝ} (hh : 0 ≤ h) (hw : Width f h) (hd : 1 ≤ d) :
    (x.upgrade (mask b f 0 1)).price (.arch σ) 0 +
      (-((h+d)/b.a) * x.loss (mask b f 0 1) - 100 * Real.exp (-d) / b.a) ≤
      x.price (.arch σ) 0 := by
  let s := (h+d)/b.a
  have s0 : 0 ≤ s := div_nonneg (add_nonneg hh (zero_le_one.trans hd)) b.pos.le
  rw [← add_sub_assoc,sub_le_iff_le_add]
  refine (hx.mask_pay b f _ s0 (-s)).trans ?_
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ (good_mask.mpr s0))
    ((hx.roll.tendsto_base _).add_const _)
  filter_upwards [Clock.eventually_ge 0] with t ht
  rw [Shot.bill,trial_cfg,trial_q,pull_mask,Shot.bill,sub_add_eq_add_sub,
    sub_le_sub_iff_right]
  refine C.arch_held (hx.valid ht) (z := ⟨b, f ∘ x.port,-s,s⟩) s0
    (by simpa [Sensor.plus] using (hx.ported ht).comp f) hd ?_
  intro i
  change d + Real.log (max 1 ‖σ (f (x.port i))‖) ≤ (h+d)/b.a * b.a
  rw [div_mul_cancel₀ _ b.pos.ne', add_comm h, add_le_add_iff_left,
    Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp_iff.mpr hh) (hw _ _)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
