module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationConcert
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tariff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpCuts
import OAI.NumberTheory.Langlands.GaloisReciprocity.FrameBasic

/-!
# Cost of a narrow glimpse of a cheap glyph
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Concert

open ArithmeticIntersections Arith Fwd Filter
open scoped Topology Ac
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}
variable {T : ETape P L} {w : ℝ} {x : Glyph t T} {ρ : ℝ}

open Glyph
variable [Full R] [ETape.DepthAPI] (h : T.Valid)


def frameMass (X : Box L) : ℝ := X.mass * X.band.lower

omit [ETape.DepthAPI] in
lemma frameMass_pos (X : Box L) : 0 < frameMass X :=
  mul_pos X.mass_pos X.band.lower_pos

include h

lemma cap (hw : 0 ≤ w) (X : Box L) : Capped (T.S X w) (bias X w) := by
  intro y
  let z := (T.radSG primeTwo X 0 w).push y
  have lo := X.band.lower_pos
  have age := X.pos
  let d := X.lowerDepth primeTwo (w-0)
  have dp : 0 ≤ d := mul_nonneg (le_max_right _ _) lo.le
  have bm : shift X - d ≤ bias X w := by
    have le : w - X.age ≤ max (w - 0 - X.age * logPrime primeTwo) 0 :=
      le_max_of_le_left (by nlinarith [log_two])
    unfold shift bias d Box.lowerDepth
    nlinarith [mul_le_mul_of_nonneg_right le lo.le]
  have iso := h.fit.radG_iso primeTwo X hw
  have rank : rk z = rk y := (len _).sb_push_monic iso.monic _
  have le : (T.S X w).d y + ↑(d * rk y) ≤ ↑(shift X * rk y) := by
    calc
      _ ≤ (T.S X 0).d z := by
        have v : (T.radSG primeTwo X 0 w).pull z = y := iso.monic.pull_push _
        simpa only [h.places.weight (Set.mem_univ primeTwo), one_mul] using!
          (h.lower primeTwo X hw).le_d (h.sharp primeTwo X hw).generic v dp
      _ ≤ _ := rank ▸ h.fit.capped X le_rfl z
  rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_sub, ← sub_mul] at le
  exact le.trans (EReal.coe_le_coe (mul_le_mul_of_nonneg_right bm ((len _).sb_nonneg y)))

lemma narrow_zero (hx : Tone t T x ρ) (room : t.L ≤ L) {ℓ ε : ℝ}
    (hl : 0 < ℓ) (fit : ℓ ≤ t.L) (he : 0 < ε) :
    ∃ c : ℝ, ∀ X : t.Frame L, X.val.band.len = ℓ →
      ∃ y, dist (x X 0) y ≤ ε * X.val.mass ∧
        Covers (T.S X 0) (shift X.val) y (X.val.age * c * frameMass X.val) := by
  obtain ⟨s,hs⟩ := h.price
  obtain ⟨c,hc⟩ := hx.2.1 (ε*ℓ) (mul_pos he hl)
  refine ⟨(T.mult * tariff s 0 ℓ + c) / ℓ, fun X len => ?_⟩
  obtain ⟨B,le,ln,ag,lo⟩ := extend_frame room X (len.le.trans fit)
  obtain ⟨y,yd,yc⟩ := hc B ln
  change Covers (T.S B 0) (shift B.val) y (budget B.val 1 c) at yc
  refine ⟨(T.resG B X 0).pull y, ?_, ?_⟩
  · rw [← hx.1.restrict trivial trivial le]
    apply ((T.resG B X 0).dist_pull_le ..).trans
    exact yd.trans_eq (by rw [ag,Box.mass,len]; ring)
  · have sh : shift B.val = shift X.val := by rw [shift,shift,ag]; simp [FBand.lower,lo]
    rw [sh] at yc
    have cd := h.fit.capped B.val le_rfl; rw [sh] at cd
    apply Covers.mono (Covers.pull (h.fit.tariff_slot hs X.val (mul_zero _).symm) yc ⟨_,rfl⟩ cd)
    apply le_of_eq
    unfold frameMass budget Box.mass FBand.lower
    rw [ag,lo,len]
    field_simp

omit h [ETape.DepthAPI] in
private lemma blur (w : ℝ) (X : Box L) :
    bias X w + X.upperDepth primeTwo (w-0) ≤
      shift X + (X.age * (1 + Real.exp X.band.len) +
        w * (Real.exp X.band.len - 1)) * X.band.lower := by
  have age := X.pos
  have lo := X.band.lower_pos
  unfold bias Box.upperDepth shift
  rw [upper_eq, sub_zero]
  calc
    _ ≤ (11*X.age - w) * X.band.lower +
        (w + X.age * 1) * (Real.exp X.band.len * X.band.lower) := by
      gcongr
      exact log_two
    _ = _ := by ring

lemma radial (hw : 0 ≤ w) (X : Box L) {z : (T.S X 0).Cut} {c : ℝ}
    (hz : Covers (T.S X 0) (shift X) z c) :
    Covers (T.S X w) (bias X w) ((T.radSG primeTwo X 0 w).pull z)
      (c + (X.age * (1 + Real.exp X.band.len) + w * (Real.exp X.band.len - 1)) *
        T.mult * frameMass X) := by
  let y := (T.radSG primeTwo X 0 w).pull z
  let d := X.upperDepth primeTwo (w-0)
  have age := X.pos
  have lo := X.band.lower_pos
  have dp : 0 ≤ d := by
    unfold d Box.upperDepth
    have : 0 ≤ logPrime primeTwo := by
      unfold logPrime; exact Real.log_nonneg (by norm_num [primeTwo])
    have := X.band.upper_pos
    rw [sub_zero]; positivity
  rw [Covers.lower] at hz ⊢
  have cash : (T.S X 0).d z ≤ (T.S X w).d y + ↑(d * rk y) := by
    simpa only [h.places.weight (Set.mem_univ primeTwo), one_mul] using!
      ((ETape.DepthAPI.depthLaws h).capture primeTwo X hw).d_le
        (h.sharp primeTwo X hw).generic (X := y) (Y := z) rfl dp
  refine le_trans ?_ (EReal.sub_le_of_le_add (hz.trans cash))
  have iso := h.fit.radG_iso primeTwo X hw
  have rank : rk y = rk z := by
    have eq : rk ((T.radSG primeTwo X 0 w).push y) = rk y := (len _).sb_push_monic iso.monic y
    rw [← eq]
    exact congrArg rk (iso.epic.push_pull _)
  rw [← EReal.coe_sub, ← rank, EReal.coe_le_coe_iff]
  have big : rk y ≤ T.mult * X.mass := by rw [← h.fit.rankS_top X w]; exact rk_mono le_top
  have pos : 0 ≤ Real.exp X.band.len - 1 := sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr X.band.len_pos.le)
  unfold d frameMass
  linarith only [mul_le_mul_of_nonneg_right (blur w X) (show 0 ≤ rk y from (len _).sb_nonneg y),
    mul_le_mul_of_nonneg_left big
      (show 0 ≤ (X.age * (1 + Real.exp X.band.len) + w * (Real.exp X.band.len - 1)) *
        X.band.lower by positivity)]

lemma smooth (hx : Tone t T x ρ) (room : t.L ≤ L) (hw : 0 ≤ w) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ → ℝ, ∀ X : t.Frame L, X.val.band.len ≤ t.L →
      ∃ y, dist (x X w) y ≤ ε * X.val.mass ∧
        Covers (T.S X w) (bias X.val w) y
          ((X.val.age * c X.val.band.len +
            w * (Real.exp X.val.band.len - 1) * T.mult) * frameMass X.val) := by
  choose! a ha using fun ℓ hl le => narrow_zero h hx room (ℓ := ℓ) hl le he
  refine ⟨fun ℓ => a ℓ + (1 + Real.exp ℓ) * T.mult, fun X le => ?_⟩
  obtain ⟨y,yd,yc⟩ := ha _ X.val.band.len_pos le X rfl
  refine ⟨_, ?_, Covers.mono (radial h hw _ yc) (le_of_eq (by ring))⟩
  have iso := h.fit.radG_iso primeTwo X hw
  have : (T.radSG primeTwo X 0 w).pull (x X 0) = x X w := by
    rw [← hx.1.stable primeTwo trivial trivial hw, iso.monic.pull_push]
  rw [← this]
  exact ((T.radSG primeTwo X 0 w).dist_pull_le ..).trans yd

lemma offer (hx : Tone t T x ρ) (hw : 0 ≤ w)
    (X : t.Frame L) {ε c : ℝ} {y} (yd : dist (x X w) y ≤ ε * X.val.mass)
    (yc : Covers (T.S X w) (bias X.val w) y (c * frameMass X.val))
    {err price} (hd : ε * X.val.mass ≤ err)
    (hp : (c + w * (ρ + ε)) * frameMass X.val ≤ price) :
    Tone.Offer x X w err price := by
  let f := T.evG X w
  refine ⟨f.push y, f.push_le_range _, ?_, ?_⟩
  · rw [dist_comm]
    exact (f.dist_push_le ..).trans (yd.trans hd)
  · have age := X.val.pos
    have lo := X.val.band.lower_pos
    have rank : rk (f.push y) ≤ (ρ + ε) * X.val.mass := by
      have e : |rk (x X w) - rk y| ≤ dist (x X w) y := by
        simpa only [dist_eq_rdist] using abs_rk_sub_le_rdist (x X w) y
      refine le_trans ((len _).sb_push_le f y) ?_
      change rk y ≤ _
      linarith [(abs_le.mp e).1, hx.2.2 X w]
    have cap' := Covers.push yc (f := f) ⟨_,rfl⟩ (cap h hw _)
    apply cap'.trans
    apply EReal.coe_le_coe
    apply le_trans _ hp
    unfold bias frameMass
    linarith only [mul_le_mul_of_nonneg_left rank (mul_nonneg hw lo.le),
      mul_nonneg (mul_nonneg age.le lo.le) (show 0 ≤ rk (f.push y) from (len _).sb_nonneg _)]

omit h [ETape.DepthAPI] in
lemma high_frameMass {q : Probe L} (hq : q.Valid) (i : Probe.Index) :
    frameMass (q.high i) = q.beta i := by
  unfold frameMass Probe.beta Probe.high Probe.scale FBand.lower
  simp [hq.lo, mul_comm]

lemma noise (hw : 0 < w) : Noise T w t where
  cap := cap h hw.le
  quiet := by
    intro q hq x ρ hx ε he
    obtain ⟨c,hc⟩ := smooth h hx hq.room hw.le he
    have lim : Tendsto (fun k => (q.ref k).age * c (q.ref k).band.len +
        w * (Real.exp (q.ref k).band.len - 1) * T.mult) q.outer (𝓝 0) := by
      simpa [Function.comp_def] using (hq.swift c).add
        ((((Real.continuous_exp.continuousAt.tendsto.comp hq.narrow).sub_const 1).const_mul w).mul_const T.mult)
    filter_upwards [lim.eventually (gt_mem_nhds he)] with k le n
    obtain ⟨y,d,cn⟩ := hc (hq.frame (k,n)) (hq.fits _)
    refine ⟨y,d, Covers.mono cn ?_⟩
    rw [← high_frameMass hq.toValid]
    refine mul_le_mul_of_nonneg_right ?_ (frameMass_pos _).le
    change (q.high (k,n)).age * c (q.high (k,n)).band.len +
        w * (Real.exp (q.high (k,n)).band.len - 1) * T.mult ≤ ε
    simpa [Probe.high] using le.le

lemma tariff (le : t.L ≤ L) (hw : 0 < w) : Concert.Tariff T w t where
  scalar := by
    intro X _
    obtain ⟨c,hc⟩ := h.price
    let v := w / X.age
    refine ⟨budget X T.mult (Glyph.tariff c v X.band.len), fun d => ?_⟩
    let B := X.shift d
    have c := h.fit.tariff_slot hc B (v := v)
      (show w = B.age * v from (mul_div_cancel₀ _ X.pos.ne').symm)
    have p := c.push (f := T.evG B w) ⟨_,rfl⟩ (h.fit.capped B hw.le)
    rw [Mor.push_top] at p
    apply p.trans
    apply EReal.coe_le_coe
    apply le_trans (sub_le_self _ (mul_nonneg (shift_pos _).le
      (show 0 ≤ rk (T.evG B w).range from (len _).sb_nonneg _)))
    apply le_of_eq
    simp [budget,FBand.lower,B,Real.exp_add,mul_assoc]
  marker := by
    intro x ρ hx B bl _ ε he
    obtain ⟨c,hc⟩ := smooth h hx le hw.le (div_pos he B.mass_pos)
    refine ⟨(B.age * c B.band.len + w * (Real.exp B.band.len - 1) * T.mult +
      w * (ρ + ε / B.mass)) * frameMass B, fun d => ?_⟩
    have mass : (B.shift d).mass = B.mass := by simp [Box.mass]
    have dl : (B.shift d).band.len ≤ t.L := by simpa using bl
    obtain ⟨y,yd,yc⟩ := hc (Terrain.shortFrame _ dl) dl
    apply offer h hx hw.le _ yd yc
    · simp [mass, B.mass_pos.ne']
    · simp [mass,frameMass,FBand.lower,Real.exp_add,mul_assoc]
  efficient := by
    intro q hq x ρ hx ε he
    let e := ε / (w+1)
    have pos : 0 < w+1 := by linarith
    have mul : e * (w+1) = ε := div_mul_cancel₀ _ pos.ne'
    have ez : 0 < e := div_pos he pos
    filter_upwards [(noise h hw).quiet hq hx e ez] with k hk n
    obtain ⟨y,yd,yc⟩ := hk n
    rw [← high_frameMass hq.toValid] at yc
    apply offer h hx hw.le _ yd yc
    · exact mul_le_mul_of_nonneg_right (by nlinarith) (Box.mass_pos _).le
    · rw [← high_frameMass hq.toValid]
      exact mul_le_mul_of_nonneg_right (by linarith) (frameMass_pos _).le


end OAI.NumberTheory.Langlands.GaloisReciprocity.Concert

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Fwd Filter
open scoped Topology

lemma Concert.exists_probe (t : Terrain) {L} (le : t.L ≤ L) (l : Ultrafilter ℤ)
    (large : (l : Filter ℤ) ≤ atTop) :
    ∃ q : Probe L, q.innerU = l ∧ Swift t q := by
  obtain ⟨r,rpos,rle⟩ := exists_rat_btwn t.L_pos
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let f (n : ℕ) : ℝ := r / (n+1 : ℝ)
  have fp (n) : 0 < f n := by unfold f; positivity
  have fl (n) : f n ≤ t.L := le_trans
    (div_le_self rpos.le (by simp)) rle.le
  have lim : Tendsto f (U : Filter ℕ) (𝓝 0) := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    simpa only [f,mul_one_div,mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r : ℝ)
  let q : Probe L :=
    ⟨U.bind (fun n => U.map (Nat.pair n)), l,
     fun k => ⟨⟨0,f k.unpair.1,fp _,by rw [sub_zero]; exact (fl _).trans le⟩,
       f k.unpair.2, fp _⟩⟩
  have len (k) : (q.ref k).band.len = f k.unpair.1 := sub_zero _
  have swift (g : ℝ → ℝ) :
      Tendsto (fun k => (q.ref k).age * g (q.ref k).band.len) q.outer (𝓝 0) := by
    simp only [len]
    intro s hs
    change ∀ᶠ n in (U : Filter ℕ), ∀ᶠ m in (U : Filter ℕ),
      f (Nat.pair n m).unpair.2 * g (f (Nat.pair n m).unpair.1) ∈ s
    simp only [Nat.unpair_pair]
    refine Eventually.of_forall fun n => ?_
    exact (lim.mul_const _).eventually (show s ∈ 𝓝 (0 * g (f n)) by simpa)
  refine ⟨q,rfl,⟨⟨large,fun _ => rfl,?_,?_,?_⟩,le,?_,swift⟩⟩
  · simp only [len]
    intro s hs
    change ∀ᶠ n in (U : Filter ℕ), ∀ᶠ m in (U : Filter ℕ),
      f (Nat.pair n m).unpair.1 ∈ s
    filter_upwards [lim.eventually hs] with n hn
    simpa using! hn
  · simpa only [mul_one] using swift (fun _ => 1)
  · intro k
    have rat (n) : f n ∈ Set.range ((↑) : ℚ → ℝ) :=
      ⟨r / (n+1 : ℚ), by push_cast; rfl⟩
    exact ⟨⟨0,Rat.cast_zero⟩,rat _,rat _⟩
  · intro i
    simpa [Probe.high, len] using fl i.1.unpair.1

theorem ConcertAPI.proved [ETape.DepthAPI] : ConcertAPI :=
  ⟨Concert.exists_probe, fun h _ le _ hw => Concert.tariff h le hw⟩

theorem AcousticAPI.proved [ETape.DepthAPI] : AcousticAPI :=
  { ConcertAPI.proved with noise := fun h => Concert.noise h }

end OAI.NumberTheory.Langlands.GaloisReciprocity
