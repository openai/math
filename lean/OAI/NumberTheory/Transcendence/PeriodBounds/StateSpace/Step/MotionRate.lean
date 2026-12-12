module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Lift
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Telescope
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface

/-!
# Unit motion: estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace PrefixActions

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Digit] in
lemma fee_dist {X : Type*} [MetricSpace X] [Space X] (x : X) :
    Fee 1 (fun y => dist y x) := ⟨.dist_left x, Geoconvex.closedBall x⟩

omit [Digit] in
lemma abs_inv_det {g : Matrix ι ι ℝ} (hg : |g.det| = 1) :
    |(g⁻¹).det| = 1 := by simp [Matrix.det_nonsing_inv, hg]

omit [Digit] in
lemma det_unit {g : Matrix ι ι ℝ} (hg : |g.det| = 1) :
    IsUnit g.det := isUnit_iff_ne_zero.mpr (abs_pos.mp (hg.symm ▸ zero_lt_one))

variable [CodeFacts] [IdentityLaw]

omit [IdentityLaw] in
lemma conjugate (J K : ℝ) :
    ∃ L, ∀ {n} {p q : Equiv.Perm (box ι n)} {g : Matrix ι ι ℝ}, |g.det| = 1 →
      Implements J g p → Implements K g q → Implements L 1 (p.trans q.symm) := by
  obtain ⟨M,s⟩ := CodeLaw.symm ι K
  obtain ⟨L,u⟩ := CodeLaw.trans ι J M
  refine ⟨L, fun {n p q g} hg hp hq => ?_⟩
  simpa [Matrix.nonsing_inv_mul _ (det_unit hg)] using u hg (abs_inv_det hg) hp (s hg hq)

lemma two (w : ℝ) (a : Bond) (J K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {n}, b.Ready S n →
        ∀ {g : Matrix ι ι ℝ}, |g.det| = 1 → ∀ {p q : Equiv.Perm (box ι n)},
          Implements J g p → Implements K g q →
          dist (run p (x.rho n)) (run q (x.rho n)) ≤ b.fee n := by
  obtain ⟨L,l⟩ := conjugate (ι := ι) J K
  obtain ⟨b,s⟩ := identity_rate (ι := ι) w a L
  refine ⟨b, ?_⟩
  intro A _ _ t wt S x hx n hn g hg p q hp hq
  rw [← dist_run (invG q), run_inv, ← run_seq]
  exact (s wt hx hn).1 _ (l hg hp hq)

lemma recap [PoolPass] (w : ℝ) (a : Bond) (J : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {n}, b.Ready S n →
        ∀ {g : Matrix ι ι ℝ}, |g.det| = 1 → ∀ {p : Equiv.Perm (box ι n)},
          Implements J g p →
          let y := run p (x.rho n)
          dist y (Arena.reynolds t.u y) ≤ b.fee n := by
  obtain ⟨T,o⟩ := CodeLaw.translation ι
  obtain ⟨K,k⟩ := CodeLaw.trans ι J T
  obtain ⟨L,l⟩ := conjugate (ι := ι) K J
  obtain ⟨b,s⟩ := identity_rate (ι := ι) w a L
  refine ⟨b, ?_⟩
  intro A _ _ t wt S x hx n hn g hg p hp
  dsimp only
  rw [← dist_run (invG p), run_inv, dist_comm]
  apply PoolPass.pass_fee t.u _ _ (fun y => dist y (x.rho n)) 1
  intro Y _
  let u := A.anchor Y t.u
  refine ⟨_, fee_dist (u ⊠ x.rho n), fun z => (dist_pack_left ..).ge, fun f => ?_⟩
  let e (y : Y) := (p.trans (Equiv.addRight (-f y))).trans p.symm
  have m y : Implements L 1 (e y) :=
    l hg (by simpa using k hg (by simp) hp (o n (-f y))) hp
  have a : u ⊠ run p (x.rho n) = run (idG ⨷ p) (u ⊠ x.rho n) := by rw [run_par, run_id]
  rw [poolTurn, a, ← run_seq, ← run_seq]
  apply (s wt hx hn).2 _ m
  intro y z
  change (y, p.symm (p z - f y)) = (y, p.symm (p z + -f y))
  rw [sub_eq_add_neg]

variable [AmbientSpace.AmbientFacts] [CoreFacts]

def shot {n : ℕ} (x : StateSpace A t ι) (p : Equiv.Perm (box ι n)) :=
  AmbientSpace.embed t (run p (x.rho n))

lemma neighbor (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {n}, b.Ready S n →
        ∀ {g : Matrix ι ι ℝ}, |g.det| = 1 →
          ∀ {p : Equiv.Perm (box ι n)} {q : Equiv.Perm (box ι (n+1))},
            Implements K g p → Implements K g q →
            dist (shot x q) (shot x p) ≤ b.fee n := by
  obtain ⟨L,l⟩ := CodeLaw.lift ι K
  obtain ⟨c,r⟩ := two (ι := ι) w a K L
  have d := a.decay_fee.const_mul 2
  apply Eventually.exists (f := atTop)
  filter_upwards [a.later_than, c.later_than, (c.decay_fee.add (d.add d)).major] with b ba bc pay
  intro A _ _ t wt S x hx n hn g hg p q hp hq
  obtain ⟨v,hv,k⟩ := l hg hp
  refine (dist_triangle _ (shot x v) _).trans ((add_le_add ?_ ?_).trans (pay n))
  · rw [shot, shot, AmbientSpace.dist_embed]
    exact (r wt hx ((bc hn).later n.le_succ) hg hq hv).trans (c.fee_anti n.le_succ)
  · have grow : radial (ι := ι) n ≤ radial (n+1) := radial_mono n.le_succ
    rw [shot, shot, ← AmbientSpace.embed_grow grow, ← k, AmbientSpace.dist_embed, dist_run,
      ← AmbientSpace.dist_embed t, AmbientSpace.embed_grow]
    exact (dist_triangle_left _ _ x.val).trans
      (add_le_add (close_dist hx (ba hn) grow) (close_dist hx (ba hn) le_rfl))

omit [IdentityLaw] [AmbientSpace.AmbientFacts] [CoreFacts] in

lemma batch_code {g : Matrix ι ι ℝ} (hg : |g.det| = 1) : BatchCode g (code g) := by
  classical
  have h : ∃ p, BatchCode g p := by
    obtain ⟨K,s⟩ := CodeLaw.compact (isCompact_singleton (x := g))
    choose p hp using s g rfl hg
    exact ⟨p, K, hp⟩
  rw [code, dite_eq_left h]
  exact h.choose_spec

omit [CoreFacts] in
lemma pin {a : Bond} {S : ℝ} {x : StateSpace A t ι} (hx : x.Close a S)
    {g : Matrix ι ι ℝ} (hg : |g.det| = 1) {p} (hp : BatchCode g p)
    {y : AmbientSpace A t ι} (hy : y.Localized)
    (h : Tendsto (fun n => shot x (p n)) atTop (𝓝 y)) :
    (x.actUnit g).val = y := by
  obtain ⟨J,j⟩ := hp
  obtain ⟨K,k⟩ := batch_code hg
  obtain ⟨b,s⟩ := two (ι := ι) t.width a J K
  have h' : Tendsto (fun n => shot x (code g n)) atTop (𝓝 y) := by
    refine h.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      b.tendsto_fee)
    filter_upwards [b.ready_eventually S] with n hn
    rw [shot, shot, AmbientSpace.dist_embed]
    exact s le_rfl hx hn hg (j n) (k n)
  rw [actUnit, (AmbientSpace.holds_of_tendsto (h'.mono_left AmbientSpace.filt_le)).form,
    val_ofVal hy.mem]

variable [Arena.Facts] [Arena.ReynoldsFact] [PoolPass]

lemma fire (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {g : Matrix ι ι ℝ}, |g.det| = 1 →
        ∀ {p : (n : ℕ) → Equiv.Perm (box ι n)}, (∀ n, Implements K g (p n)) →
          (x.actUnit g).val.Close b S ∧
          ∀ n, b.Ready S n → dist (shot x (p n)) (x.actUnit g).val ≤ b.fee n := by
  obtain ⟨c,r⟩ := neighbor (ι := ι) w a K
  obtain ⟨d,s⟩ := recap (ι := ι) w a K
  apply Eventually.exists (f := atTop)
  filter_upwards [c.later_than, d.later_than,
    (c.telescope.decay_fee.add d.decay_fee).major] with b bc bd pay
  intro A _ _ t wt S x hx g hg p hp
  let f n := shot x (p n)
  let y := limUnder atTop f
  obtain ⟨h,k⟩ := Bond.tendsto_of_step (f := f) (fun n hn => r wt hx hn hg (hp _) (hp _))
  have m : y.Close b S := by
    intro n hn
    have cap := caps_restrict (radial n) x
    refine ⟨Arena.reynolds t.u (run (p n) (x.rho n)), ⟨cap.ordered,
      Arena.lower_reynolds (Arena.Lower.run cap.lower _) cap.ordered, Arena.upper_reynolds _ _⟩,
      (dist_triangle _ (f n) _).trans ((add_le_add (k (bc hn)) ?_).trans (pay n))⟩
    dsimp only [f, shot]
    rw [AmbientSpace.dist_embed]
    exact s wt hx (bd hn) hg (hp _)
  rw [pin hx hg ⟨_,hp⟩ m.localized h]
  refine ⟨m, fun n hn => ?_⟩
  rw [dist_comm]
  exact (k (bc hn)).trans ((le_add_of_nonneg_right (d.fee_nonneg _)).trans (pay n))

lemma single (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {n}, b.Ready S n → ∀ {g : Matrix ι ι ℝ}, |g.det| = 1 →
          ∀ p : Equiv.Perm (box ι n), Implements K g p →
            dist (AmbientSpace.embed t (run p (x.rho n))) (x.actUnit g).val ≤ b.fee n := by
  have c : IsCompact {g : Matrix ι ι ℝ | ∀ i j, g i j ∈ Metric.closedBall 0 K} :=
    isCompact_pi_infinite fun _ : ι => isCompact_pi_infinite fun _ : ι =>
      isCompact_closedBall (0 : ℝ) K
  obtain ⟨L,s⟩ := CodeLaw.compact c
  obtain ⟨b,r⟩ := fire (ι := ι) w a (max K L)
  refine ⟨b, ?_⟩
  intro A _ _ t wt S x hx n hn g hg p hp
  have m i j : g i j ∈ Metric.closedBall 0 K := by
    have k := hp.1 (Pi.single j 1)
    rw [Matrix.mulVec_single_one, Pi.norm_single, norm_one, mul_one] at k
    exact mem_closedBall_zero_iff.mpr ((norm_le_pi_norm _ i).trans k)
  choose q hq using s g m hg
  let f := Function.update q n p
  have h k : Implements (max K L) g (f k) := by
    by_cases e : k = n
    · subst k
      simpa [f] using hp.mono (le_max_left K L)
    · simpa [f,e] using (hq k).mono (le_max_right K L)
  simpa only [shot, f, Function.update_self] using (r wt hx hg h).2 n hn

lemma compact (w : ℝ) (a : Bond) {s : Set (Matrix ι ι ℝ)} (c : IsCompact s) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ g ∈ s, |g.det| = 1 → (x.actUnit g).Close b S := by
  obtain ⟨K,k⟩ := CodeLaw.compact c
  obtain ⟨b,r⟩ := fire (ι := ι) w a K
  refine ⟨b, ?_⟩
  intro A _ _ t wt S x hx g gm hg
  choose p hp using k g gm hg
  exact (r wt hx hg hp).1

lemma localized {x : StateSpace A t ι} (hx : x.Localized) {g : Matrix ι ι ℝ} (hg : |g.det| = 1) :
    (x.actUnit g).Localized := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,r⟩ := compact t.width a (isCompact_singleton (x := g))
  exact ⟨_,r le_rfl (x := x) h g rfl hg⟩

end PrefixActions

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
