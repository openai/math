module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Ledger
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SamplingAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Auction
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.NegligibleParameters
import OAI.NumberTheory.Langlands.GaloisReciprocity.ReduceOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Pulse projection, assembly

Run the auction at a huge scale with the dial, the load, and (for each
low panel separately) a meridian. Internal hypotheses from the finite
lemmas, passing to negligible costs. The pulse can now be only softly
bounded.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

open Analysis.Langlands

open Filter

open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

variable {I : Type} {U : UFrame I} (s : Frame U)
    {g : I → Geo} {A B : I → Alphabet}

private lemma from_power {x : I → ℝ} (n : ℕ) (hn : n ≠ 0)
    (h : ∀ i, (x i)^n = (s i).d) : Negligible s.M (U.cls x) := by
  apply s.m_huge.negligible_iff.mpr
  intro k
  have he : (U.cls x)^n = s.d := by unfold Frame.d; ultra with i; exact h i
  apply le_of_pow_le_pow_left₀ hn (by have := s.m_huge.pos; positivity)
  rw [← abs_pow, he, inv_pow, ← pow_mul]
  exact s.m_huge.negligible_iff.mp (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.dneg s) _

lemma negligibleδ : Negligible s.M (U.cls fun i => δ (s i)) :=
  from_power s 8 (by decide) (fun _ => δ_eight _)

lemma negligible4 : Negligible s.M (U.cls fun i => δ (s i)^4) :=
  from_power s 2 (by decide) (fun i => by rw [← pow_mul]; exact δ_eight _)

variable {s}

lemma close_of_sq {X : I → Type} [∀ i, PseudoMetricSpace (X i)]
    {x y : ∀ i, X i} (h : ∀ᶠ i in U.f, dist (x i) (y i) ^ 2 ≤ δ (s i)^4) :
    s.Close x y := by
  apply CostLE.negligible _ hd_nonneg
  apply CostLE.of_sq _ le_rfl
  rw [zero_pow (by decide : 2 ≠ 0)]
  apply CostLE.of_bound (negligible4 s)
  rw [zero_add]
  ultra [h] with i hi
  exact hi

lemma negligible_of_abs {x y : U.H ℝ} (hy : Negligible s.M y) (h : |x| ≤ y) :
    Negligible s.M x :=
  negligible_abs.mp ((CostLE.of_le h |>.trans (CostLE.zero hy)).negligible (abs_nonneg x))

lemma contracts {a b : Arenas g} {p : ∀ i, Beam (a i).scene.toScreen (b i).scene.toScreen}
    (h : ∀ᶠ i in U.f, _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.Narrow (p i) (4 * δ (s i)^4) ∧ (b i).scene.rank = 1) :
    Contracts s a b p := by
  let q {A} (x : a.Flags A) : b.Flags A := fun i => (p i).flag (x i)
  have he := (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.num s 4).mul_negligible (negligible4 s)
  have ds {A} {x y : a.Flags A} (hx : s.Sized x) (hy : s.Sized y) :
      s.CostLE (s.hd (q x) (q y)) (s.hd x y) := by
    apply CostLE.of_bound (he.mul_moderate (hx.hd hy))
    ultra [h] with i hi
    exact (hi.1.dist_le ..).trans (by rw [add_mul, one_mul])
  refine ⟨ds, ?_⟩
  intro A x y hx hy
  have prep {x : a.Flags A} (hx : s.Tame x) : ∃ (r : I → ℝ) (z : a.Flags A),
      Moderate s.M (U.cls r) ∧ (∀ᶠ i in U.f, 0 ≤ r i ∧ (z i).InRange (-r i) (r i)) ∧
      s.Close x z ∧ s.Sized (q z) ∧ s.Close (q z) (q x) := by
    obtain ⟨r, hr, hr', z, hz, c⟩ := hx.obtain_pos
    refine ⟨r, z, hr', hz.mono (fun i hi => ⟨(hr i).le, hi⟩), c, ?_, ?_⟩
    · exact Tame.sized ⟨r, hr', Soft.of_inRange
        (hz.mono fun _ hi => Beam.flag_inRange _ hi)⟩
    · apply Close.symm
      exact ((ds hx.sized (hx.sized.close c)).trans (CostLE.zero c)).negligible hd_nonneg
  obtain ⟨_, x', mx, rx, cx, sx, tx⟩ := prep hx
  obtain ⟨_, y', my, ry, cy, sy, ty⟩ := prep hy
  refine (cx.hp cy hx.sized hy.sized).trans (CostLE.trans ?_ (tx.hp ty sx sy))
  apply CostLE.of_bound ((((_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.num s 7).mul_negligible he).mul_moderate mx).mul_moderate my)
  ultra [h, rx, ry] with i hi xx yy
  dsimp [q]
  linarith [(abs_le.mp (hi.1.transfer hi.2 xx.1 yy.1 xx.2 yy.2)).1,
    (p i).rebate_nonneg (x' i) (y' i)]

/-- Clip the pulse. -/
def clipped (r : I → ℝ) (u : Pulses g A B) : Pulses g A B :=
  fun i => { u i with
    fresh := clip (r i) (u i).fresh
    v₁ := clip (r i) (u i).v₁
    v₂ := clip (r i) (u i).v₂
    v₃ := clip (r i) (u i).v₃ }

variable {H L : I → Box} {G r R M : I → ℝ} {u : Pulses g A B}
    {P : Set Nat.Primes} {w : Nat.Primes → ℝ} {d : ℝ}

lemma clip_capped (hu : s.Safe u r) (hr : ∀ᶠ i in U.f, 0 < r i) :
    ∀ᶠ i in U.f, Capped (r i) (clipped r u i) := by
  filter_upwards [hu.fraction, hr] with i h hi
  exact ⟨h.1, h.2, clip_range hi.le _, clip_range hi.le _, clip_range hi.le _, clip_range hi.le _⟩

lemma close_fire (hu : s.Safe u r)
    (a : Arenas g) (ha : a.Sound s) {x y : a.Flags A} (h : s.Close x y) :
    s.Close (fun i => (a i).fire (clipped r u i) (x i)) (fun i => (a i).fire (u i) (y i)) := by
  have hf := h.adjoin hu.fresh.close_clip.symm
  have hi := hf.interp (ha.act_close (fun i => (u i).gate) hf) hu.fraction
  exact ((hi.add (hu.v₁.close_clip.symm.play _)).add (hu.v₂.close_clip.symm.play _)).add
    (hu.v₃.close_clip.symm.play _)

/-- A monthly sampler setup. -/
structure Booth (s : Frame U) (g : I → Geo) (H : I → Box) (G r R M : I → ℝ) where
  canvas : ∀ i, Canvas (g i) (H i)
  works : ∀ᶠ i in U.f, Works (g i)
  dial : ∀ᶠ i in U.f, Dial (s i) (g i) (H i) (G i) (r i) (R i) (M i)
  fit : ∀ᶠ i in U.f, (canvas i).Fit (s i) (δ (s i))
  radius : Moderate s.M (U.cls M)

namespace Booth

variable (h : Booth s g H G r R M)

def market : Market s g H where
  canvas := h.canvas
  R := M
  δ i := δ (s i)
  works := h.works
  radius := h.radius
  small := negligibleδ s

variable {p : Pools g H L} {a : View p}

lemma glass (hl : s.Low L)
    (hp : ∀ᶠ i in U.f, Meridian P w d (δ (s i)^4) (p i))
    (ha : ∀ᶠ i in U.f, Atlas P (a i)) : h.market.Glass a where
  aim := by
    filter_upwards [h.dial, h.market.sound, hl, hp, h.fit] with i t f l m c
    exact t.aim f l m c
  factor := by
    apply negligible_of_abs (negligible4 s)
    ultra [hp] with i hi
    exact hi.factor
  high := by
    apply contracts
    filter_upwards [hp, h.market.sound] with i m f
    exact ⟨m.narrow_left f, m.rank⟩
  low := {
    toContracts := contracts (by
      filter_upwards [hp, h.market.sound] with i m f
      exact ⟨m.narrow_right f, m.rank⟩)
    left := h.market.sound.mono fun _ f => Geo.scene_sound _ f.toSlotLaw _
    right := ha.mono fun _ t => t.sound
    respects := ha.mono fun _ t => t.low }
  friendly := by
    refine ⟨fun i => 5 * (G i * (L i).mass * (2*(s i).c^2)), ?_, ?_⟩
    · apply negligible_of_abs (negligible4 s)
      ultra [h.dial, h.fit] with i t c
      exact t.rate_bound c.lo
    · filter_upwards [h.dial, h.market.sound, hl] with i t f l
      exact (t.low_account l).friendly f

private lemma limited_std (x : ℝ) : Limited (U.std x) := by
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  refine limited_iff.mpr ⟨n, ?_⟩
  ultra with i
  exact hn.le

lemma alignment
    (hp : ∀ᶠ i in U.f, Meridian P w d (δ (s i)^4) (p i))
    (ha : ∀ᶠ i in U.f, Atlas P (a i)) :
    Alignment s P w d a where
  aligned := ha.mono fun _ t => t.toAligned
  weight := by
    apply negligible_of_abs ((negligible4 s).mul_moderate
      (limited_std (U := U) (2 * (1 + |d|))).moderate)
    ultra [hp] with i m
    exact m.mean

include h in
lemma pulse (hb : Books)
    (hc : ∀ᶠ i in U.f, Charts (s i) (g i) P w d)
    (hu : s.Safe u r) (hr : Moderate s.M (U.cls R))
    {y : Base g A} (hy : s.Activated g R y) :
    ∃ z, s.Activated g M z ∧ s.Transfer P w d r H u y z := by
  have hf := h.market.sound
  have hcap := clip_capped hu (h.dial.mono fun _ t => t.pos)
  obtain ⟨x, hx⟩ : ∃ x : (above g H).Flags A,
      ∀ᶠ i in U.f, Load (s i) (G i) (R i) (y i) (x i) := by
    apply U.eventually_exists.mp
    filter_upwards [h.dial, hf, hy] with i t f v
    exact t.load f v
  let q := fun i => (above g H i).fire (clipped r u i) (x i)
  apply h.market.auction (q := q) hu.fraction ((hy.soft hf).tame hr)
  · constructor
    · filter_upwards [h.dial, hf, hcap, hx, h.fit] with i t f k m c
      exact (t.fire_ready hb f k m c).1
    · ultra [h.dial] with i t
      exact t.large_r
    · intro C D hd
      filter_upwards [h.dial, hf, hcap, hx, h.fit, hd] with i t f k m c v
      exact (t.fire_ready hb f k m c).2 _ v
  · exact close_fire hu (above g H)
      (hf.mono fun _ f => Geo.scene_sound _ f.toSlotLaw _)
      (close_of_sq (hx.mono fun _ t => t.dist_sq))
  · intro L hl
    obtain ⟨p, hp⟩ : ∃ p : Pools g H L,
        ∀ᶠ i in U.f, Meridian P w d (δ (s i)^4) (p i) := by
      apply U.eventually_exists.mp
      filter_upwards [h.dial, hf, hl, hc] with i t f l v
      exact t.meridian f l v
    obtain ⟨a, ha⟩ : ∃ a : View p, ∀ᶠ i in U.f, Atlas P (a i) := by
      apply U.eventually_exists.mp
      filter_upwards [hp, hf] with i m f
      exact ⟨_, m.atlas f⟩
    refine ⟨p, a, h.glass hl hp ha, alignment hp ha, ?_⟩
    have hm : s.Close (a.sent x) (a.start y) := by
      apply close_of_sq
      filter_upwards [hx, hl, hp] with i m l n
      exact m.matched l n.globe
    refine Close.trans ?_ (close_fire hu (fun i => (a i).top) (ha.mono fun _ t => t.sound) hm)
    apply close_of_sq
    filter_upwards [h.dial, hf, hcap, hx, hl, hp, ha] with i t f k m l n a'
    exact t.commute hb f k m l n.globe a'

include h in
lemma seed {x : Fresh g A} (hx : s.Soft r x) :
    ∃ z, s.Activated g M z ∧ s.Close z (fun i => (g i).F.board.play (x i)) := by
  obtain ⟨D, hd, c⟩ := hx.mono (t := M) (by ultra [h.dial] with i t; exact t.large_r)
  obtain ⟨z, hz, hz'⟩ := h.market.seed D hd (by
    filter_upwards [h.dial, h.market.sound, h.fit, hd] with i t f c v
    exact t.ready_static f c v)
  exact ⟨z, hz, hz'.trans ((Close.symm c).play _)⟩

end Booth

lemma booth (hw : ∀ᶠ i in U.f, Works (g i))
    (hg : ∀ᶠ i in U.f, 1 ≤ G i ∧ (g i).C.Budget (s i) (G i))
    (hh : s.High H) (hr : 0 < U.cls r) (hR : 0 ≤ U.cls R)
    (he : ∀ i, M i = R i + raise (G i) (r i)) (hm : Moderate s.M (U.cls M)) :
    Nonempty (Booth s g H G r R M) := by
  have hm' : 10 * U.cls M * (U.cls fun i => δ (s i)) ≤ 1 := by
    have e := ((_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.num s 10).mul hm).mul_negligible (negligibleδ s)
    exact (LtO.lt e.infinitesimal zero_le_one).le
  have hd : ∀ᶠ i in U.f, Dial (s i) (g i) (H i) (G i) (r i) (R i) (M i) := by
    unfold Frame.High at hh
    ultra [hg, hh, s.large, hr, hR, hm'] with i f b l z v w
    exact ⟨l, b, f.2, f.1, z, v, he i, w⟩
  have (i : I) : Nonempty (Canvas (g i) (H i)) :=
    ⟨(Canvas.exists_canvas _ _ 1 1 Nat.zero_lt_one Nat.zero_lt_one).choose⟩
  obtain ⟨c, hc⟩ := U.eventually_exists.mp (hd.mono fun _ t => t.canvas)
  exact ⟨c, hw, hd, hc, hm⟩

lemma projector (hb : Books)
    (hw : ∀ᶠ i in U.f, Works (g i))
    (hc : ∀ᶠ i in U.f, Charts (s i) (g i) P w d)
    (hg : s.Budget g)
    (hr : 0 < U.cls r) (hm : Moderate s.M (U.cls r)) :
    ∃ B, Projector s g P w d r B := by
  obtain ⟨G, hg, hg'⟩ := hg
  let B := fun i => raise (G i) (r i)
  have mb : Moderate s.M (U.cls B) := by
    rw [show U.cls B = 100 * (U.cls G + U.cls r) by ultra with i; rfl]
    exact (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.num s 100).mul (hg.add hm)
  refine ⟨B, ?_, mb, ?_, ?_⟩
  · ultra [hg', hr] with i h hi
    have : 0 < G i := zero_lt_one.trans_le h.1
    unfold B raise
    positivity
  · have ex := s.large.mono fun _ t => exists_high t
    obtain ⟨_, b, _⟩ := ex.exists
    have : Nonempty Box := ⟨b⟩
    obtain ⟨H, hh⟩ := U.eventually_exists.mp ex
    obtain ⟨a⟩ := booth (R := fun _ => 0) hw hg' hh hr (by ultra with i; exact le_rfl)
      (fun _ => (zero_add _).symm) mb
    exact fun _ _ hx => a.seed hx
  · intro A E p R y H hR hy hh hp
    have mm : Moderate s.M (U.cls fun i => R i + B i) := hR.add mb
    obtain ⟨a⟩ := booth hw hg' hh hr hy.pos.le (fun _ => rfl) mm
    exact a.pulse hb hc hp hR hy

lemma works [Surface.SamplingAPI] (g : Geo) (hf : g.F.Sound) : Works g where
  sound := hf
  sampling := hf.sampling
  reduction X := (hf.toSlotLaw.reduction X).dist_le
  free F _ _ := by rw [Fee.pay_play, hf.cost_total, mul_zero, EReal.coe_zero]
  nonneg _ := Fee.pay_nonneg _ (hf.cost_total .high) _
  run p _ _ _ := (Fee.pay_run _ p _).le

/-- Projection theorem modulo Books, with prime balance and surface sampling. -/
public theorem assembly [PrimeBalance] [Surface.SamplingAPI] (hb : Books) : Projection where
  get {I U} s g P w d r hf hg hco hp hpnt hw hr hm := by
    obtain ⟨C, hC⟩ := PrimeBalance.balance P w d hco hpnt hw
    refine projector hb (hf.mono fun i => works (g i)) ?_ hg hr hm
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h : ∀ᶠ i in U.f, C ≤ (s i).M := by
      have h' := huge_iff.mp s.m_huge n
      unfold Frame.M at h'
      ultra [h'] with i h
      exact (hn.trans h).le
    filter_upwards [hp, h] with i p t
    exact ⟨p, fun hH hL => hC _ t _ _ _ hL hH⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
