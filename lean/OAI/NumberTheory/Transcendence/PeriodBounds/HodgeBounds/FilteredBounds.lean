module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.JointEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShortRecovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Ideal
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Square

/-!
# A glaze

A quantitative reduction of ShortRecovery to realizing each short
shortStepChain at finite replica counts by an accurate loop
that approximately fixes two configurations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration

open Arena Filter Equiv OAI.NumberTheory.Transcendence.Schanuel Circuit AnnularComparison AnnularComparison.Rect
open scoped Alphabet _root_.Topology

variable [Digit] {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  {X Y : Type} [Alphabet X] [Alphabet Y]

section

variable [OperatorBounds] [Stabilize.{1,1}]

/-- Unzip a joint cast state. -/
def duo (c : G.Cast F (Dome F.C S)) (x : G (X × Y)) :
    AuxiliaryCompletion F.C S (F.page c.n X ◇ F.page c.n Y) :=
  run (invG (F.zipG c.n X Y)) (c.act x).val

/-- Frozen in the joint system, to specified tolerance in macro units. -/
def Frozen (c : G.Cast F (Dome F.C S)) (x : G (X × Y)) {M : Safe F.C.mood}
    (u : ax (F.page c.n X) (F.page c.n Y) M ⇝ ax (F.page c.n X) (F.page c.n Y) M)
    (d : ℝ) : Prop :=
  let z := duo c x ⊠ AuxiliaryCompletion.o F.C S M
  dist z (run u z) ≤ d * uMac F.k c.n

/-- Use a paired ringing target instead, allowing also a small
difference in the young system. -/
lemma frozen_move {s : G.Season F (Dome F.C S)} (h : s.SimultaneousHodgeBounds) (hk : 1 < F.k)
    {v : G (X × Y)} {x : G X} {y : G Y} {a b} (ha : s.Rings x a) (hb : s.Rings y b)
    {d : ℝ} (hd : 0 < d) (le : dist v (x ⊠ y) ≤ d * √(Real.log F.k)) :
    ∀ᶠ c : G.Cast F (Dome F.C S) in s.L,
      ∀ {M : Safe F.C.mood}
        (u : ax (F.page c.n X) (F.page c.n Y) M ⇝ ax (F.page c.n X) (F.page c.n Y) M),
      Frozen c v u d → Rect.shift u (a c) (b c) (AuxiliaryCompletion.o F.C S M) ≤ 5 * d * uMac F.k c.n := by
  have lt : dist v (x ⊠ y) < 2 * d * √(Real.log F.k) :=
    le.trans_lt (mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.mpr (Real.log_pos hk)))
  filter_upwards [(h.distance (s.rings_act v) (h.prod ha hb)).eventually
    (gt_mem_nhds lt)] with c hc M u fr
  have close : dist (duo c v) (a c ⊠ b c) ≤ 2*d*uMac F.k c.n := by
    rw [F.mac_unit, mul_comm (F.unit _), ← mul_assoc, ← div_le_iff₀ (F.unit_pos _),
      duo, ← dist_run (g := F.zipG c.n X Y), run_inv']
    exact le_of_lt hc
  unfold Rect.shift operand
  refine (dist_triangle4 _ (duo c v ⊠ AuxiliaryCompletion.o F.C S M) (run u (duo c v ⊠ AuxiliaryCompletion.o F.C S M)) _).trans
    ?_
  rw [dist_run, dist_pack_right, dist_pack_right, dist_comm (_ ⊠ _) (duo c v)]
  unfold Frozen at fr
  dsimp only at fr
  refine (add_le_add (add_le_add close fr) close).trans ?_
  exact le_of_eq (by ring)

/-- Shortcut for a single paired choice of sectors. -/
def Echoes (c : G.Cast F (Dome F.C S)) (π : Perm (X × Y))
    (v b : G (X × Y)) (d : ℝ) : Prop :=
  ∃ (M : Safe F.C.mood)
    (p : ∀ i, Perm (ax (F.page c.n X) (F.page c.n Y) M i)),
    Paint F c.n M p (fun σ => σ = π ∨ σ = π⁻¹) ∧
    ∃ u, Accurate F (ax (F.page c.n X) (F.page c.n Y) M) u.mat p ∧
      Frozen c v u d ∧ Frozen c b u d

/-- Every short loop admits a calibrating gate, through a season. -/
def FilteredBounds (thermal : Arena → ℝ → Prop) : Prop :=
  ∀ (t : Therm) (L : ℕ) (R D : ℝ), ∀ d > (0 : ℝ), ∃ δ > (0 : ℝ),
  ∀ᶠ k in Filter.atTop,
    ∀ {A : Arena}, thermal A k →
    ∀ {X : Type} [Alphabet X] [AddCommGroup X], width X ≤ R * Real.log k →
    ∀ (hot : Bool) (π : Perm (X × X)) (x : A (X × X)),
      Caps t.l t.u x → BoundedStepChain t k D δ L x x π →
      ∃ (G : Glow A) (F : ThermalInput) (S : Mask (Safe F.C.mood)) (s : G.Season F (Dome F.C S)),
        F.k = k ∧ FlagTests.FlagTemplateLaws F.C ∧ s.SimultaneousHodgeBounds ∧
        ∀ᶠ c : G.Cast F (Dome F.C S) in s.L,
          Echoes c π (debut G t 0 x) (G.tile (X × X) (edge t hot)) d

end

variable [Stabilize.{1,1}] [Guarded] [Ideals] [Facts]

private lemma lower_payout
    {s : G.Season F (Dome F.C S)} (h : s.SimultaneousHodgeBounds)
    (hl : FlagTests.FlagTemplateLaws F.C) (hk : 1 < F.k)
    {I : Type} [Fintype I] [DecidableEq I]
    {t : Therm} {N : ℕ} {d : ℝ} (hd : 0 < d)
    (small : t.width * idealFrac (Nat.card I) N F.k ≤ 5*d)
    {hot : Bool} {π : Perm (X × X)}
    {y x : G X}
    (cal : ∀ᶠ c : G.Cast F (Dome F.C S) in s.L,
      Echoes c π (y ⊠ x) (G.tile (X × X) (edge t hot)) d)
    {K : Region} {m : X ≃ (I → Word K) × Unit} {e : X ≃ (I → Word K)}
    (ma : Made hot K m e π N) (mb : Made hot K m e π⁻¹ N)
    {cut : ℤ} (ext : dist x (G.bilevel (cutExt K e cut) 0 t.width)
      ≤ d * √(Real.log F.k)) :
    t.width * √(dim I K cut hot) ≤
      dist y (G.tile X (edge t hot)) + 40*d*√(Real.log F.k) := by
  have ba : s.Rings (G.tile X (edge t hot))
      (fun c => AuxiliaryCompletion.put S (AnnularComparison.anchor F (F.page c.n X) hot t.width)) := by
    cases hot
    · exact h.zero X
    · exact h.tile X _ t.width_nonneg
  have ex := h.step (cutExt K e cut) le_rfl t.width_nonneg
  have cold : dist (G.tile (X × X) (edge t hot)) (G.tile X (edge t hot) ⊠
      G.tile X (edge t hot)) ≤ d * √(Real.log F.k) := by
    rw [G.tile_prod _ _ (edge_nonneg t hot), dist_self]
    positivity
  rw [← edge_dim G _ _ e, dist_comm, dist_comm y]
  refine le_of_tendsto_of_tendsto (h.distance ba ex)
    ((h.distance ba (s.rings_act y)).add_const (40*d*√(Real.log F.k))) ?_
  have vy : dist (y ⊠ x) (y ⊠ G.bilevel (cutExt K e cut) 0 t.width) ≤ d * √(Real.log F.k) := by
    rw [dist_pack_left]; exact ext
  filter_upwards [cal, frozen_move h hk ba ba hd cold, frozen_move h hk
    (s.rings_act y) ex hd vy] with c ca f g
  obtain ⟨M,p,paint,u,acc,fx,fb⟩ := ca
  rw [div_le_iff₀ (F.unit_pos _), add_mul, div_mul_cancel₀ _ (F.unit_pos _).ne',
    show 40*d*√(Real.log F.k)*F.unit c.n = 8*(5*d*uMac F.k c.n) by rw [F.mac_unit]; ring]
  have mp := uMac_pos hk c.n
  refine metric_swap u (by positivity)
    ((ba.balanced c).symm.trans (ex.balanced c)) (f _ fb) (g _ fx) ?_
  have good := paint.mono (ok' := fun σ => Made hot K m e σ N) (by
    rintro _ (rfl | rfl)
    · exact ma
    · exact mb)
  rw [AuxiliaryCompletion.dist_put]
  refine (Ideals.lowerShift hl hk good cut le_rfl t.width_nonneg
    (fun _ => rfl)).trans (add_le_add ?_ ?_)
  · rw [← AuxiliaryCompletion.put_hallO, Rect.shift, operand,
      ← AuxiliaryCompletion.put_pack, ← AuxiliaryCompletion.put_pack, ← AuxiliaryCompletion.put_run, AuxiliaryCompletion.dist_put]
    exact Guarded.shift_le acc ..
  rw [idealErr_eq]
  exact mul_le_mul_of_nonneg_right small mp.le

theorem FilteredBounds.wring {thermal} (h : FilteredBounds thermal) : ShortRecovery thermal := by
  intro I _ _ t L N R D ε he
  let d := ε/40
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨δ,hδ,b⟩ := h t L R D _ hd
  refine ⟨min δ d, lt_min hδ hd,?_⟩
  have top := (tendsto_idealFrac (Nat.card I) N).const_mul t.width
  rw [mul_zero] at top
  filter_upwards [b, top.eventually (ge_mem_nhds (show 0 < 5*d by positivity)),
    eventually_gt_atTop 1]
    with k b small hk A ht X _ _ width hot K m e cut π ma mb y x hy hx shortStepChain ext
  obtain ⟨G,F,S,s,rfl,hl,chor,cal⟩ := b ht width hot π _ (hy.pack hx)
    (BoundedStepChain.weaken shortStepChain hk.le le_rfl (min_le_left ..))
  rw [show ε = 40*d by unfold d; ring,
    ← debut_dist G le_rfl hy (caps_extreme hot), debut_extreme]
  rw [debut_pack G le_rfl hy hx] at cal
  refine lower_payout (cut := cut) chor hl hk hd small cal ma mb ((ext G).trans ?_)
  exact mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
