module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Combat
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Discord
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeTest
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeBasic

/-!
# Slot detectors
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open FieldSetup Scope Quake MGL Compression ArithmeticIntersections.Meters EN Real Filter _root_.Topology

variable {K : LabelKit} {G : Geo K} {R : RateAtlas K} {A : Lab K} {I : Type} {i : I}

private theorem adjust {ρ w V C g e u : ℝ} {x y : I → ℝ → State G A}
    (hr : 0 ≤ ρ) (hw : 0 ≤ w) (he : 0 ≤ e) (he' : (V+C) * u^2 ≤ e^2)
    (hd : ∀ t, 0 ≤ t → ∀ j, dist (x j t) (y j t) ≤ u * t * √w)
    (hy : NegativeTest ρ (ρ*w*V) (ρ*w*C) (ρ*w*(g+2*e)) 0 y i) :
    NegativeTest ρ (ρ*w*V) (ρ*w*(C+e)) (ρ*w*g) 0 x i := by
  obtain ⟨z, b, hb, hen, hx, hl⟩ := hy
  have shift {t} (ht : 0 ≤ t) (j) :
      |ρ*z.pulse 0 (x j t) - ρ*z.pulse 0 (y j t)| ≤ t*ρ*w*e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, ← mul_sub, mul_pow]
    refine (mul_le_mul_of_nonneg_left (z.pulse_sub_sq ..) (sq_nonneg ρ)).trans ?_
    have hen0 := z.energy_nonneg 0
    calc
      _ ≤ ρ^2 * (z.energy 0 * (u*t*√w)^2) := by gcongr; exact hd _ ht _
      _ ≤ _ := by
        rw [mul_pow (u*t), sq_sqrt hw]
        linear_combination (ρ * (u*t)^2 * w) * hen + (ρ*t*w)^2 * he'
  have h0 : 0 ≤ ρ*w*e := by positivity
  refine ⟨z, b+ρ*w*e, by linarith, by linarith, ?_, fun j hj ↦ ?_⟩
  · filter_upwards [hx, self_mem_nhdsWithin] with t ha (ht : 0 < t)
    linear_combination ha + (abs_le.mp (shift ht.le i)).2
  · filter_upwards [hl _ hj, self_mem_nhdsWithin] with t ha (ht : 0 < t)
    linear_combination ha + (abs_le.mp (shift ht.le j)).1

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {s : Bool}
variable [HaveTrajectory]

open scoped Matrix.Norms.Operator in
public theorem small_move (S : FieldSetup F) (c : ℝ) (hc : 0 < c) :
    ∃ a > 0, ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ g ∈ S.chart.cube (a*r), ∀ b,
      ‖(S.move b g).val - 1‖ ≤ c*r := by
  obtain ⟨B, hB, hb⟩ := S.okLie.bound
  have h := S.okLie.chart_ok.toLocal
  obtain ⟨d, hd, hh⟩ := Metric.eventually_nhds_iff.mp (h.bound.and (h.near_cube hb))
  let a := min (d/2) (c/B)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, ha, ?_⟩
  rintro r ⟨hr, hr'⟩ g hg (_|b)
  · have ha' : a * r < d := (mul_le_of_le_one_right ha.le hr').trans_lt
      ((min_le_left ..).trans_lt (by linarith))
    obtain ⟨h1, h2⟩ := hh (y := a * r) (by rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity)])
    apply (h2 _ hg).trans
    apply (mul_le_mul_of_nonneg_left (h1 _ hg) hB.le).trans
    have : a * B ≤ c := (le_div_iff₀ hB).mp (min_le_right ..)
    linarith [mul_le_mul_of_nonneg_right this hr, mul_nonneg hc.le hr]
  · simp [FieldSetup.move, mul_nonneg hc.le hr]

private structure Scene (l : S.Scope p) (n : ℕ) (B L : ℝ) where
  a : ℕ
  A : ℝ
  D : Set (AutoSpace S.n F)
  U : Set l.J
  c : ℝ
  γ : ℝ
  err : ℝ
  e : ℝ
  C : ℝ
  tol : ℝ
  sm : ℝ

variable {n : ℕ} {B L : ℝ}

private abbrev Scene.arena (s : Scene l n B L) : Arena l :=
  ⟨n, s.D, s.U, s.c*L, s.γ/2, s.err, s.C+s.e, s.tol, s.sm⟩

private def maxDim (S : FieldSetup F) :=
  Finset.univ.sup fun b ↦ Nat.card (S.Idx b)

open scoped Matrix.Norms.Operator in
private structure Ready (v : Scene l n B L) (m : Micro) (k w u : ℝ) : Prop where
  torch : l.Torch B n v.a v.A v.c v.D v.U k
  lit : l.Backlit B n v.D v.U k
  bound {q : l.Quake} {s} {x : q.Site s} (hx : v.arena.Allows x)
      (t : S.clock.Color) (ht : ‖t‖ ≤ B) (i b j) :
    (x.path (S.dial t i) b j).Bounded k
  c : 0 ≤ v.c
  e : 0 < v.e
  err : 3*v.e ≤ v.err
  gap : 4*v.e ≤ v.γ
  test : Antiphon (maxDim S) v.A v.γ v.e v.C m
  good : Resonant m
  soot : (m.lg ^ 11 + v.C) * (5*m.soot)^2 ≤ v.e^2
  warp (b) : Warp (S.Idx b) L w
  move : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ g ∈ S.chart.cube (v.sm*r), ∀ b,
    ‖(S.move b g).val - 1‖ ≤ w*u^16*r
  u_small : u ∈ Set.Icc (0:ℝ) 1
  tol : (u+10*m.soot)^2 + m.soot/2 ≤ v.tol

variable [SpliceAPI] [ThermalNaturalAPI] [Fr.API p.val] [Digit.ShellAPI] [PlayedAPI]

private theorem one_row {v : Scene l n B L} {m k c u} (h : Ready v m k c u)
    {t} (ht : Ordered p q.shape s t) (hb : ‖t‖ ≤ B)
    (i b j) {M : Lab finiteKit} {r} {z : Msg (S.Idx b) Unit M}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hf : z.Focus L r) (hn : z.smooth = none)
    (hz : RipeAt m k z) (hl : ∀ a, z.σ a ≤ L * k * r)
    {Q : Choir R G p} (hq : Q.Valid) (w : PosReal) {ρ : ℝ} (hp : 0 < ρ) :
    Combat v.arena (S.dial t i) b j
      (fun x : q.Site s ↦ (Q.sing m z (x.path (S.dial t i) b j)).take w)
      r ρ (ρ * w) (ρ * w * z.disp (G.pull (R 1)) 1) := by
  let d := S.dial t i
  let P := Q.model w
  have play : Player P w := hq.player w
  let X (x : q.Site s) := x.path d b j
  let Z (x : q.Site s) τ := played P z (X x).Λ (X x).M τ
  let Y (x : q.Site s) τ := (Q.sing m z (X x)).point τ w
  have sane (x) : (X x).Sane :=
    l.kinematics.sane x.realized (l.kinematics.sorted (subset_closure ht) i).toReady b j
  have tune {x : q.Site s} (hx : v.arena.Allows x) :=
    hq.inTune h.good hz (sane x) (h.bound hx _ hb i b j)
  have hw : 0 < (w : ℝ) := w.prop
  have warp {x y g τ} (hg : g ∈ S.chart.cube (v.sm*r)) (hτ : 0 ≤ τ)
      (hs : (X x).See (X y) (S.move b g)⁻¹ τ) :
      dist (Z x τ) (Z y τ) ≤ u*τ*√w := by
    rw [dist_comm]
    apply h.warp b play hz.valid hr hf h.u_small (sane y).step (sane x).step hτ
      _ (h.move _ hr _ hg b)
    simpa using hs.symm
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change ρ * (_ * (Q.sing m z (X x)).variance) = _
    rw [(tune hx).variance_eq, mul_assoc]
  · intro x y hx hy g hg τ hτ hs
    have hd : dist (Y x τ) (Y y τ) ≤ (u+10*m.soot)*τ*√w := by
      refine (dist_triangle4 _ (Z x τ) (Z y τ) _).trans ?_
      rw [dist_comm (Z y τ)]
      refine (add_le_add (add_le_add ((tune hx).error w hτ) (warp hg hτ hs))
        ((tune hy).error w hτ)).trans_eq ?_
      ring
    have hd2 := pow_le_pow_left₀ dist_nonneg hd 2
    rw [mul_pow _ (√_), sq_sqrt hw.le] at hd2
    change ρ * dist (Y x τ) (Y y τ)^2 ≤ τ^2*(ρ*w*v.tol)
    have he : (u+10*m.soot)^2 ≤ v.tol :=
      (le_add_of_nonneg_right (half_pos m.soot_pos).le).trans h.tol
    linear_combination ρ * hd2 + (ρ*w*τ^2) * he
  · intro x y hx hy a ha hg he
    obtain ⟨E, hE, _, he, hx', hy'⟩ := h.lit hx.1 hy.1 hy.2 a ha he _ ht hb i b j
    have hd := discord hE he hx' hy' hw.le play (h.good.shell play hz)
    let z' := x.window a
    filter_upwards [hd, self_mem_nhdsWithin] with τ hτ (ht : 0 < τ)
    have hw' : dist (Z z' τ) (Z x τ) ≤ u*τ*√w := by
      rw [dist_comm]
      exact warp hg ht.le (l.detection.window x a d b j τ)
    have hd : dist (Z z' τ) (Z y τ) ≤
        dist (Y x τ) (Y y τ) + (u+10*m.soot)*τ*√w := by
      apply (dist_triangle _ (Z x τ) _).trans
      have h4 := dist_triangle4 (Z x τ) (Y x τ) (Y y τ) (Z y τ)
      rw [dist_comm (Z x τ) (Y x τ)] at h4
      have hx' : dist (Y x τ) (Z x τ) ≤ _ := (tune hx).error w ht.le
      have hy' : dist (Y y τ) (Z y τ) ≤ _ := (tune hy).error w ht.le
      linear_combination hw' + h4 + hx' + hy'
    have sq (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
      linear_combination sq_nonneg (a-b)
    have hh := hτ.trans ((pow_le_pow_left₀ dist_nonneg hd 2).trans (sq _ _))
    rw [mul_pow _ (√_), sq_sqrt hw.le] at hh
    change _ ≤ ρ * dist (Y x τ) (Y y τ)^2
    linear_combination (ρ/2) * hh + (ρ*w*τ^2) * h.tol
  · intro I x a hx g hg
    have ed : z.disp (G.pull (R 1)) 1 = z.disp (G.pull (R w)) w := by
      unfold Msg.disp correction
      rw [← (hq.sameConstants 1 w).c2_eq]
      rfl
    rw [ed]
    apply NegativeTest.up
      (y := fun k τ ↦ Y (x k) τ) (o := 0)
    have hd := (h.good.shell play hz).disp.2
    have hh := (mul_le_mul_of_nonneg_right (add_le_add hd (le_refl v.C)) (sq_nonneg _)).trans h.soot
    apply adjust hp.le hw.le h.e.le hh (fun _ ht k ↦ (tune (hx k)).error w ht)
    obtain ⟨σ, hσ, heq, -⟩ := hf
    have hf r := h.torch.lit (x r) (hx r).1 (hx r).2 _ ht hb i b j
    choose dur hd using hf
    obtain ⟨_, _, ha⟩ := h.test (Finset.le_sup (f := fun b ↦ Nat.card (S.Idx b)) (Finset.mem_univ b))
      play hz hn heq _ (hd a) 1 one_pos
    have test := ha.test (i := a) (u := fun y ↦ (x y).entry v.a d b j (dur y))
      (δ := g+2*v.e) hp.le hw.le one_pos hd
    specialize test ?_
    · rcases hg with h1 | ⟨h1, hb', hx'⟩
      · change g ≤ -v.err at h1
        left; linarith [h.err]
      · change g ≤ v.γ/2 at h1
        right
        refine ⟨by linarith [h.gap], ?_⟩
        subst b
        intro y hy
        apply Site.sep_entry (hd a)
        intro hhide
        apply hx' y hy
        obtain ⟨o⟩ := (Nat.card_pos_iff.mp hz.dim_pos).1
        have hlo := hl o
        have hso := hz.separation o
        rw [heq] at hlo hso
        obtain ⟨w, hw, hc, hxy⟩ := h.torch.shadow (hx a).1 (hx y).1 (hx a).2 (hx y).2 hσ
          (hso.trans (exp_le_one_iff.mpr (by simp; positivity))) hb hhide
        refine ⟨_, hw, S.chart.cube_mono ?_ hc, hxy⟩
        apply (div_le_iff₀ h.torch.pos).mpr
        change _ ≤ v.c*L*r*k
        exact (mul_le_mul_of_nonneg_left hlo h.c).trans_eq (by ring)
    simp only [one_pow, mul_one] at test
    exact test

omit [HaveTrajectory] [SpliceAPI] [ThermalNaturalAPI] [Digit.ShellAPI] [PlayedAPI] in
private theorem soot_poly (n : ℕ) :
    Tendsto (fun m : Micro ↦ m.lg^n * m.soot) (comap Micro.M atTop) (𝓝 0) := by
  have h : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
    tendsto_log_atTop.comp tendsto_comap
  apply squeeze_zero (fun m ↦ by have := m.lg_pos; positivity) _
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h)
  intro m
  have := m.lg_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by nlinarith [m.lg_gt])

public theorem armedLaw [ShellAPI] [WarpAPI] [AntiphonAPI] (l : S.Scope p)
    (hr : S.UniformRoof) : ArmedLaw l := by
  intro n B
  obtain ⟨a, A, hA, c, hc, U, hU0, hU, hT⟩ := l.torch hr B n
  refine ⟨U, hU0, hU, ?_⟩
  obtain ⟨γ, hγ, hg⟩ := AntiphonAPI.exists_reply (maxDim S) A hA
  intro L hL
  obtain ⟨w, hw, hw'⟩ : ∃ w > 0, ∀ b, Warp (S.Idx b) L w := by
    have ht : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    refine Eventually.exists (f := 𝓝[>] 0) ?_
    apply ht.and
    rw [eventually_all]
    intro b
    obtain ⟨w, hw, h⟩ := WarpAPI.warp (S.Idx b) L
    filter_upwards [Ioc_mem_nhdsGT hw] with x hx
    exact Warp.mono _ h hx.2
  refine ⟨c*L, by positivity, γ/2, by positivity, ?_⟩
  intro err herr
  let e := min (err/3) (γ/4)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C, hC, ha⟩ := hg e he
  refine ⟨C+e, by positivity, ?_⟩
  intro tol ht
  obtain ⟨u, hu, hu1, hut⟩ : ∃ u > 0, u ≤ 1 ∧ u^2 < tol := by
    obtain ⟨u, hu, hut⟩ := exists_between (show 0 < min 1 (√tol) by positivity)
    exact ⟨_, hu, (hut.trans_le (min_le_left ..)).le,
      (lt_sqrt hu.le).mp (hut.trans_le (min_le_right ..))⟩
  obtain ⟨sm, hsm, hmove⟩ := small_move S (w*u^16) (by positivity)
  refine ⟨sm, hsm, ?_⟩
  intro D hD
  let v : Scene l n B L := ⟨a, A, D, U, c, γ, err, e, C, tol, sm⟩
  obtain ⟨H, _, hh⟩ := l.heights.compact_bound B n hD
  obtain ⟨k₀, hk⟩ := eventually_atTop.1
    ((hT D hD).and ((l.backlit B n hD hU).and (eventually_ge_atTop H)))
  refine ⟨k₀, ?_⟩
  have hs : Tendsto Micro.soot (comap Micro.M atTop) (𝓝 0) := by simpa using soot_poly 0
  have hp := ((soot_poly 11).add (hs.const_mul C)).mul (hs.const_mul 25)
  simp only [mul_zero, add_zero] at hp
  have hq := (((hs.const_mul 10).const_add u).pow 2).add (hs.div_const 2)
  simp only [mul_zero, add_zero, zero_div] at hq
  filter_upwards [ha, ShellAPI.fire, hs.eventually (gt_mem_nhds (show 0 < 1/3 by norm_num)),
    hp.eventually (gt_mem_nhds (show 0 < e^2 by positivity)), hq.eventually (gt_mem_nhds hut)]
    with m hm hfire hsoot hp hq
  have ready k (hk' : k₀ ≤ k) : Ready v m k w u := by
    obtain ⟨hT', hl, hH⟩ := hk k hk'
    refine ⟨hT', hl, ?_, hc.le, he, ?_, ?_, hm, ⟨hfire, ?_⟩, ?_, hw', hmove, ⟨hu.le, hu1⟩, le_of_lt hq⟩
    · intro _ _ x hx t ht i b j
      apply Traj.Bounded.mono (hh x.realized hx.1 ?_ ht i b j) hH
      change x.base.toAuto ∈ _
      rw [x.toAuto_base]
      exact hx.2
    · change 3*e ≤ err
      linarith [show e ≤ err/3 from min_le_left ..]
    · change 4*e ≤ γ
      linarith [show e ≤ γ/4 from min_le_right ..]
    · change m.soot < 1/3 at hsoot
      linarith
    · change (_ + C) * _ ≤ e^2
      change _ < e^2 at hp
      linear_combination hp
  rintro q s t ht hb i b j M r z ⟨hr, hf, hn, k, hk, hz, hl⟩
  exact one_row (ready k hk) ht hb i b j hr hf hn hz hl

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
