module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SectorTests
public import OAI.NumberTheory.Langlands.QR

import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.RamPrimes
import OAI.NumberTheory.Langlands.FinPlace.FrobRestrict
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds
import OAI.NumberTheory.Langlands.Profile.ColoredMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pools

/-!
# First pitch estimates

Use the depth comparison on singleton labels in three regimes.
#1, a literal inclusion of ideals, at cofinite places
(`Flashes`). #2, an actual inclusion of slots if full.
#3, a bounded error when not yet full, via broadening and
the QR comparison.

Color splitting follows because disjoint colors have comaximal
words. Again, use literal digit tests, this time for the rank.
-/

public section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Filter Digit Price

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {n : ℕ} {F : GField} {p : Nat.Primes} [BoxBranchAPI]

section
variable {w : FinPlace F} {σ : F →+* Cp p}
  {g : F.G} {x y u t H : ℝ} {j : ℤ}

lemma sees_leg (hp : PlaceNorm w σ) {h : F.G}
    (hw : y-x ≤ logP p) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hd : H < (t-u) * (Real.exp x * coeff w j g h)) :
    Sees o σ (.colored x y {g} u) (.colored (x+j*logP p) (y+j*logP p) {h} t) H := by
  simpa only [zero_add] using sees_single hp o 0 hu ht hw hd

lemma sees_shift (hp : PlaceNorm w σ) (hr : w.ramIdx ℚ = 1)
    (hw : y-x ≤ logP p) (hu : 0 ≤ u) (ht : u ≤ t)
    (hd : H < (t-u)*Real.exp (min x (x+j*logP p))*logP p) :
    Sees o σ (.colored x y {g} u)
      (.colored (x+j*logP p) (y+j*logP p) {g * w.arFrob ℚ ^ j} t) H := by
  by_cases hj : j = 0
  · clear hd
    subst j
    simp only [Int.cast_zero,zero_mul,add_zero,zpow_zero,mul_one]
    apply sees_of_le
    intro z
    simp only [Profile.colored,Profile.coe_bar,Set.indicator]
    split
    · exact max_le_max ht le_rfl
    · exact le_rfl
  apply sees_leg hp hw hu (hu.trans ht)
  have he : logPrime w.p = logP p := by unfold logPrime; rw [hp.prime]
  rw [(matched_frob w j g).coeff_nonzero_shift hj,hr,he,Nat.cast_one,div_one]
  rw [show min x (x+_) = x + min 0 (↑j * logP p) by rw [add_min,add_zero],
    Real.exp_add,Real.exp_monotone.map_min,Real.exp_zero] at hd
  convert hd using 1
  ring

end

lemma has_flashes (o : OrdFrame) (T : PlaceTower) : Flashes o T := by
  intro F n h
  have he : ∀ᶠ p : Nat.Primes in cofinite, p ∉ ramPrimes F := by
    simpa [eventually_cofinite] using finite_ramPrimes F
  filter_upwards [he] with p hp v g x y u t hw hu ht H hH
  let w := v.val.restrict (GField.incl h)
  have hr := (notMem_ramPrimes F p).mp hp w ((v.val.p_restrict _).trans v.property)
  have e : GField.res h (v.val.arFrob ℚ) = w.arFrob ℚ :=
    FinPlace.eq_arFrob_restrict _ (Subsingleton.elim ..) rfl hr
      (fun _ => (GField.incl_res ..).symm)
  have hd : H < (t-u)*Real.exp (min x (x + ↑(-1 : ℤ)*logP p))*logP p := by
    push_cast
    rw [neg_one_mul,min_eq_right (by linarith [logP_pos p]),
      Real.exp_add,Real.exp_neg, show Real.exp (logP p) = p.val from
        Real.exp_log (by exact_mod_cast p.prop.pos)]
    convert hH using 1
    ring
  simpa [e,sub_eq_add_neg] using sees_shift (g:=g) (o:=o) (through_norm h v) hr hw hu ht hd

namespace Machine

lemma Full.pitch (hm : M.Full) : M.Pitch := by
  intro F n h v m W x y g j u t a b w L z hr hw hu ht _ hd
  let f : Profile F.G := .colored x y {g} u
  let e : Profile F.G := .colored (x+z) (y+z) {g * w.arFrob ℚ ^ j} t
  have he : e.Step := Profile.step_bar ..
  rcases le_total W.w e.mass with htop|hfit
  · rw [hm.toSlots.slot_top he htop]
    exact (M.ar n).sp_mono v le_top _ _
  have hf : f.mass ≤ W.w := by
    refine le_trans ?_ hfit
    unfold f e
    rw [Profile.mass_single,Profile.mass_single, add_sub_add_right_eq_sub]
    gcongr
  let d : AbovePrime (T.K n) v.p := ⟨v,rfl⟩
  apply sees_end (hm.tests h d) (Profile.step_bar ..) he hf hfit
  intro q _ hq
  exact sees_shift (through_norm h d) hr hw hu ht (hq.trans_le hd)

lemma Medium.distant [Win.RoomAPI] (hh : M.Medium)
    (n : ℕ) (m : o.Axes) (W : o.Width) (v : FinPlace (T.K n))
    (Q : (M.ar n).Room (M.shift n) v (tape (T.K n) m W))
    (b c : Bin (T.K n)) (j : ℤ) (α : ℝ)
    (hm : 0 < m.ρ) (hb : b.profile.mass ≤ W.w)
    (hx : c.x = b.x + j * logPrime v.p) (hl : c.ℓ = b.ℓ) (he : c.h = b.h)
    (ha : 0 < α) (hle : α ≤ b.h * Real.exp b.x * coeff v j b.g c.g) :
    let x := Q.prism.send (M.pulse m α W b)
    let y := Q.prism.send (M.pulse m α W c)
    gap x y = gap y x ∧
      v.toPlace.weight * gap x y ≤ m.ρ * b.ω * b.fee (M.C (T.K n)) W.w := by
  have eq : b.profile.mass = c.profile.mass := by
    rw [b.profile_mass,c.profile_mass,hl,he]
  apply pulse_gap hh hm ha eq le_rfl Q hb
  let d : AbovePrime (T.K n) v.p := ⟨v,rfl⟩
  have hp : PlaceNorm v (through T le_rfl d) := by
    simpa [GField.incl,FinPlace.restrict_id,d] using through_norm le_rfl d
  filter_upwards [eventually_ge_atTop 0, eventually_active v.p b.profile,
    eventually_active v.p c.profile] with y hy hb' hc s t hs hst ht
  apply sees_end (hh.activated le_rfl d) (b.stroke_step s) (c.stroke_step t)
    (hb'.mono (b.stroke_le (hst.le.trans ht)) (OrdFrame.width_w hy).ge)
    (hc.mono (c.stroke_le ht) (OrdFrame.width_w hy).ge)
  intro u _ hu
  rw [sub_zero] at hu
  rw [Bin.stroke,Bin.stroke,hx,hl,he,leg,leg,add_right_comm b.x]
  refine sees_leg hp ?_ (mul_nonneg b.h_pos.le hs) (mul_nonneg b.h_pos.le (hs.trans hst.le)) ?_
  · rw [add_sub_cancel_left]
    exact b.length_bound _
  · refine hu.trans_le ((mul_le_mul_of_nonneg_left hle
      (sub_nonneg.mpr hst.le)).trans_eq ?_)
    ring

lemma Medium.distantGap [Win.RoomAPI] (hh : M.Medium) : M.DistantGap := by
  intro n m W v Q b c j α hm hb _ hx hl he ha hle
  refine hh.distant _ _ _ _ Q b c j α hm ?_ hx hl he ha hle
  rw [← b.mass, ← GField.card_G] at hb
  exact (le_mul_of_one_le_left b.profile_mass_pos.le (by exact_mod_cast Nat.card_pos)).trans hb

variable {s t : Set F.G} {x y : ℝ}

private lemma apart {w : FinPlace F} {σ : F →+* Cp p} (hp : PlaceNorm w σ)
    (hw : y-x ≤ logP p) (hn : ∀ g ∈ s, ∀ h ∈ t, ¬Matched w 0 g h)
    (u z : ℝ) (i : ℕ) :
    IsCoprime (glyph σ u i (.colored x y s z)) (glyph σ u i (.colored x y t z)) := by
  have e (s : Set F.G) : Profile.colored x y s z = Profile.colored x y s (max z 0) := by
    ext
    simp [Profile.colored,Profile.coe_bar]
  rw [e s,e t,glyph,glyph,word_bar _ _ _ _ _ (le_max_right _ _),
    word_bar _ _ _ _ _ (le_max_right _ _)]
  rcases (hits p u x y).eq_empty_or_nonempty with he|⟨k,hk⟩
  · simp [he]
    exact ⟨1,0,by simp⟩
  rw [hit_only hw hk, Finset.prod_singleton, Finset.prod_singleton]
  refine IsCoprime.pow (IsCoprime.prod_left (fun g hg => IsCoprime.prod_right fun h hh => ?_))
  have ne : ¬Matched w (k-k) g h := by
    rw [sub_self]
    exact hn g (Set.Finite.mem_toFinset _ |>.mp hg) h (Set.Finite.mem_toFinset _ |>.mp hh)
  have e : BoxMatch _ (seed σ (k,g)) (seed σ (k,h)) 0 :=
    (BoxBranchAPI.branch _ _).match_diff ((sheet_iff hp g h k k).not.mpr ne)
  apply mem_boxPair.mp
  rw [e.eq,boxSlice_of_nonpos _ _ le_rfl]
  trivial

private lemma silence {w : FinPlace F} {σ : F →+* Cp p} (hp : PlaceNorm w σ)
    (hw : y-x ≤ logP p) (hn : ∀ g ∈ s, ∀ h ∈ t, ¬Matched w 0 g h)
    (z H : ℝ) :
    printLimit σ o (.colored x y s z) (.colored x y t z) H = 0 := by
  let f := Profile.colored x y s z
  let e := Profile.colored x y t z
  have hi (i : ℕ) (u : ℝ) : slotIdeal σ f 0 H i u ⊔ slotIdeal σ e 0 H i u = ⊤ := by
    rw [slotIdeal_eq,slotIdeal_eq]
    exact (Ideal.eq_top_iff_one _).mpr ((boxPair_le _).mpr
      ⟨Submodule.mem_sup_left (boxPair_left _ _),Submodule.mem_sup_right (boxPair_left _ _)⟩
      (mem_boxPair.mpr (apart hp hw hn u z _)))
  have h : printRun σ f e H = (fun _ => 0) := by
    funext i
    simp [printRun, hi,boxReal,boxLen_subsingleton]
  exact (show Tendsto (printRun σ f e H) o.U.f (nhds 0) by rw [h]; exact tendsto_const_nhds).limUnder_eq

omit [BoxBranchAPI] in
lemma colored_sup (u : ℝ) :
    Profile.colored x y s u ⊔ .colored x y t u = .colored x y (s ∪ t) u := by
  ext z
  simp only [Profile.sup_apply, Profile.colored,Profile.coe_bar,Set.indicator,
    TimeGroup.mem_rect, Set.mem_union]
  by_cases h : z.1.toAdd ∈ Set.Ioc x y
  · by_cases hs : z.2 ∈ s <;> by_cases ht : z.2 ∈ t <;> simp [h,hs,ht]
  simp [h]

lemma Full.split (hm : M.Full) (h : F ≤ T.K n) (v : FinPlace (T.K n))
    (m : o.Axes) {W : o.Width} {u a b : ℝ}
    (hw : y-x ≤ logPrime v.p)
    (hn : ∀ g ∈ s, ∀ h' ∈ t, ¬Matched (v.restrict (GField.incl h)) 0 g h')
    (hf : (Profile.colored x y (s ∪ t) u).mass ≤ W.w)
    (hab : a ≤ b) :
    M.sp n v (M.slot F m W (.colored x y s u)) a b ⊓
      M.sp n v (M.slot F m W (.colored x y t u)) a b = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [rk_bot]
  rw [← colored_sup] at hf
  let d : AbovePrime (T.K n) v.p := ⟨v,rfl⟩
  exact ((hm.tests h d).meet (Profile.step_bar ..) (Profile.step_bar ..) hf hab).trans_le (by
    rw [silence (through_norm h d) hw hn, mul_zero])

lemma Full.colorSplit (hm : M.Full) : M.ColorSplit := by
  intro F n h v m W x y s t u a b hr hw hd hf hab
  apply hm.split h v m hw _ hf hab
  intro g hg h' hh hm
  rw [matched_unram hr,zpow_zero,mul_one] at hm
  exact Set.disjoint_left.mp hd hg (hm ▸ hh)

end Machine

theorem scout_theory_of [Win.RoomAPI] : ScoutTheory where
  pitch := Machine.Full.pitch
  colorSplit := Machine.Full.colorSplit
  flashes := has_flashes
  distantGap := Machine.Medium.distantGap
  period := Machine.Medium.hasPeriod

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

namespace OAI.NumberTheory.Langlands.AR

/-- Disjointness suffices for an exact binary splitting. Apply repeatedly. -/
lemma sp_sup_of_disjoint {I : Type} {n : I → ℝ} {R : AR n} {v : I} {X : R.C}
    {U V : Sb (R.gen X)} {a b : ℝ} (h : R.sp v U a b ⊓ R.sp v V a b = ⊥) :
    R.sp v U a b ⊔ R.sp v V a b = R.sp v (U ⊔ V) a b := by
  apply eq_of_le_of_rk_ge (sup_le (R.sp_mono v le_sup_left ..) (R.sp_mono v le_sup_right ..))
  rw [← add_zero (rk (_ ⊔ _)),
    ← (show rk (R.sp v U a b ⊓ R.sp v V a b) = 0 by rw [h,rk_bot]),
    rk_sup_add_rk_inf,R.rk_sp,R.rk_sp,R.rk_sp,
    ← mul_add, ← rk_sup_add_rk_inf]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (rk_bot.symm.trans_le (rk_mono bot_le)))
    (le_max_right ..)

end OAI.NumberTheory.Langlands.AR

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

open Price

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {n : ℕ} {F : GField} [BoxBranchAPI]

/-- First tape cluster crossing. Use also with x and y the endpoints
of the *translated*, thinner band, and pitch reversed (`coeff_swap`).
Assumes both requests fit. -/
lemma Full.cluster (hm : M.Full) (h : F ≤ T.K n) (v : FinPlace (T.K n)) (m : o.Axes)
    {W : o.Width} {x y u t a b k : ℝ} {j : ℤ} {s r : Set F.G}
    (hw : y-x ≤ logPrime v.p) (hu : 0 ≤ u) (ht : 0 ≤ t) (hs : s.Nonempty) (hr : r.Nonempty)
    (hk : 0 ≤ k) (hc : ∀ g ∈ s, ∀ h' ∈ r, (j ≠ 0 ∨ g ≠ h') →
      k ≤ coeff (v.restrict (GField.incl h)) j g h')
    (hle : b-a ≤ (t * r.ncard - u * s.ncard) * (Real.exp x * k)) :
    let f := Profile.colored x y s u
    let z := j * logPrime v.p
    let e := Profile.colored (x+z) (y+z) r t
    f.mass ≤ W.w → e.mass ≤ W.w →
    M.sp n v (M.slot F m W f) a b ≤ M.sp n v (M.slot F m W e) a b := by
  intro f z e h1 h2
  classical
  let d : AbovePrime (T.K n) v.p := ⟨v,rfl⟩
  apply sees_end (hm.tests h d) (Profile.step_bar ..) (Profile.step_bar ..) h1 h2
  intro t' ht' hd
  have reps (S : Set F.G) (hn : S.Nonempty) : PoolReps ⊥ S.toFinset := by
    simp [PoolReps,pool_bot,hn]
  simpa [pools,pool_bot] using! sees_blocks (j:=j) (H:=t') (through_norm h d) o 0
    (reps s hs) (reps r hr) (by simpa [pool_bot,poolCoeff_bot] using hc) hk hu ht hw
    (by simpa [Set.ncard_eq_toFinset_card'] using hd.trans_le hle)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine
