module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Env
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Meter
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Shape
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Analytic
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ValidEvaluation


noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux PuiseuxBounds MarkedSystems Arith Real

variable {X : Type} [Fintype X]
  {A I : Type} [CommRing A]
  {B : I → Build A} {m : Option (Sheet A)} {V : I → Finset A}

section Arch

variable {s z : ℂ} {h : Bool → ℝ} {e : ℕ+} {p : ℕ}
  {σ : qbar →+* ℂ} {g : Matrix X X (Puiseux Bool qbar)}

/-- Price realization at a point in the open disk product
(vertically punctured). -/
private lemma glow {b : ℝ}
    (q : Quote (mesh e) none σ h (pin e p) b g)
    (hs : ‖s‖ < exp (-h true)) (nz : z ≠ 0) (hz : ‖z‖ ^ e.val < exp (-h false)) :
    AbsoluteM σ (fuse s z) g ∧
    (∀ i j, DifferentiableAt ℂ (fun y => evalM σ y g i j) (fuse s z)) ∧
    opNorm none (evalM σ (fuse s z) g) ≤ exp (b + (-log (‖z‖ ^ e.val)) * p) := by
  let L := -log (‖z‖ ^ e.val)
  let r := fuse (h true) L
  have hl : h false < L := by
    simpa [L] using neg_lt_neg ((log_lt_iff_lt_exp (by positivity)).mpr hz)
  have hr : h ≤ r := by rintro (_|_); exact hl.le; exact le_rfl
  have ez : ‖z‖ = rad (mesh e) r false := by
    simp [r, mesh, L, rad, neg_div, mul_div_cancel_left₀ _ (show (e.val : ℝ) ≠ 0 by positivity),
      exp_log (norm_pos_iff.mpr nz)]
  have hi : Inside (mesh e) (pin e p) r (fuse s z) := by
    constructor
    · rintro (_|_)
      · exact ez.le
      simpa [rad, mesh, r] using hs.le
    · rintro (_|_)
      · exact fun _ => ez
      simp
  have ha := q.bulk.absolute_arch rfl q.pole hi hr
  refine ⟨ha, ?_, by simpa only [depth_pin] using! q.bulk.op_le_arch rfl q.pole hi hr⟩
  let y (i : Bool) : ℂ := rad (mesh e) h i
  have eq i : ‖y i‖ = rad (mesh e) h i := by simp [y, abs_of_pos (rad_pos ..)]
  intro i j
  refine (q.bulk.absolute_arch rfl q.pole ⟨fun k => (eq k).le,
    fun k _ => eq k⟩ le_rfl i j).holomorphic
    ?_ (ha i j).1
  intro k
  rw [eq]
  cases k
  · rw [fuse_z, ez]
    exact exp_strictMono (neg_lt_neg
      (div_lt_div_of_pos_right hl (Nat.cast_pos.mpr (mesh e false).pos)))
  · simpa [rad, mesh]

private lemma on (w : Ink) (f : Fare) (tag : Tag w e f g) :
    Quote (mesh e) none σ (w.h (Emb.ofCompleted none σ)) (pin e f.1)
      (f.2 (Emb.ofCompleted none σ)) g := by
  have h := tag (Emb.ofCompleted none σ)
  rw [Emb.cHom_ofCompleted] at h
  exact h

end Arch

private def size (t : ℕ) : ℕ := 2 ^ t * 10

private def Offered (a : Rig B) (m : Option (Sheet A)) (V : I → Finset A)
    (t : ℕ) (w : Ink) (f : Fare) : Prop :=
  ∀ {D} {X : Type} [Fintype X] [DecidableEq X] {g : Matrix X X (Puiseux Bool qbar)},
    Knot (a.Steps m V D) t g → Tag w a.e (f + w.tick (size t * D)) g

variable {a : Rig B} {w : Ink} {f : Fare} {t : ℕ}

private lemma open_bill (lit : Lit w a m V) (sale : Offered a m V t w f)
    {σ : qbar →+* ℂ} {s z : ℂ} {M H₀ : ℝ}
    (hs : ‖s‖ < exp (-(w.s (Emb.ofCompleted none σ))))
    (nz : z ≠ 0)
    (hz : ‖z‖ ^ a.e.val < exp (-(w.z (Emb.ofCompleted none σ))))
    (hsM : w.s (Emb.ofCompleted none σ) ≤ M)
    (one : 1 ≤ M)
    (base : f.2 (Emb.ofCompleted none σ) ≤ H₀) (pole : f.1 ≤ H₀) :
    a.Bloom m V t σ s z (size t * M) H₀ := by
  have lit_up j {x} (r : a.Tip m j x) (hx : inside V (a.i j) x) (y) :
      Absolute σ (fuse s z) (r.π y) ∧
      DifferentiableAt ℂ (fun t => eval σ t (r.π y)) (fuse s z) := by
    obtain ⟨p, o, light⟩ := (lit j hx r).2.reed y
    obtain ⟨ha, hd, _⟩ := glow (on (σ := σ) w (p, o) (g := box _) light) hs nz hz
    exact ⟨ha () (), hd () ()⟩
  refine ⟨fun j _ r hx y => (lit_up j r hx y).1, fun j _ r hx y => (lit_up j r hx y).2, ?_⟩
  intro D X _ _ g hg
  obtain ⟨ha, hd, hop⟩ := glow (on (σ := σ) _ _ (sale hg)) hs nz hz
  let L := -log (‖z‖ ^ a.e.val)
  have hL : 0 ≤ L := neg_nonneg.mpr (log_nonpos (by positivity) (hz.le.trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr (w.z.nonneg _)))))
  have hm : 0 ≤ M := zero_le_one.trans one
  have hn : 0 ≤ H₀ := (f.2.nonneg _).trans base
  refine ⟨ha, hd, ?_⟩
  rw [posLog_eq_log_max_one (opNorm_nonneg ..),
    log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left ..)), max_le_iff, sub_eq_add_neg]
  refine ⟨one_le_exp_iff.mpr (mul_nonneg (by positivity) (add_nonneg zero_le_one hL)),
    hop.trans (exp_le_exp.mpr ?_)⟩
  change (f.2 _ + ↑(size t * D) * w.s _) + L * ↑(f.1 + size t * D) ≤ _ * (1 + L)
  rw [mul_add, mul_one, mul_comm L, add_comm _ H₀, mul_right_comm _ M, ← Nat.cast_mul,
    Nat.cast_add]
  exact add_le_add (add_le_add base (mul_le_mul_of_nonneg_left hsM (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_right (add_le_add pole
      (le_mul_of_one_le_right (Nat.cast_nonneg _) one)) hL)

section Field

variable {K : Type} [Field K] [NumberField K]
  {e : ℕ+} {g : Matrix X X (Puiseux Bool qbar)}

private lemma level {n : ℕ}
    (h : Tag w e (f + w.tick n) g) (v : Emb qbar) :
    Quote (mesh e) v.base v.cHom (fun _ => w.s v)
      (pin e (2 * n + f.1)) (f.2 v) g := by
  have flat : w.h v ≤ fun _ => w.s v := by rintro (_|_); exact w.zs v; exact le_rfl
  refine ((h v).mono flat (fun _ => w.s.nonneg v) le_rfl le_rfl).discount ?_
  intro i hi
  change 0 ≤ _ ∧ f.2 v + n * w.s v + depth _ _ (i + pin e (f.1 + n)) ≤ _
  rw [show 2 * n + f.1 = f.1 + n + n by omega, pin_add e _ n, ← add_assoc,
    depth_add_right (k := pin e n), depth_pin]
  exact ⟨add_nonneg ((h v).pole i hi) (pin_nonneg _ _), le_of_eq (by ring)⟩

private def mint (w : Ink) (φ : K →+* qbar)
    (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b) : Wage K where
  a p σ := w.s.press φ (Emb.ofCompleted p σ)
  b p _ := b p
  a_nonneg _ _ := (w.s.press φ).nonneg _
  b_nonneg _ _ := nn _
  a_sum := (w.s.press φ).total.summable
  b_sum := by simpa
  local_eq _ _ _ he := ⟨w.s.press_eq_norm _ he, rfl⟩

variable {φ : K →+* qbar} {b : Option Nat.Primes → ℝ}
  {nn : ∀ p, 0 ≤ b p} {sm : Summable b}

private lemma minted {n gap : ℕ} (h : Tag w e (f + w.tick n) g) (hg : OnM φ g)
    (top : ∀ v : Emb qbar, f.2 v ≤ b v.base) (cap : 2 * n ≤ gap) :
    ((mint w φ b nn sm).paid e (gap + f.1)).Full (downM φ g) := by
  have Q p σ : Quote (mesh e) p σ (fun _ => w.s.press φ (Emb.ofCompleted p σ))
      (pin e (gap + f.1)) (b p) (downM φ g) := by
    refine press_quote φ w.s hg (fun v hv => ?_)
    subst p
    exact (level h v).mono le_rfl (fun _ => w.s.nonneg _)
      (pin_mono _ (Nat.add_le_add_right cap _)) (top v)
  exact ⟨(Q none (qbar.subtype.comp φ)).pole, fun _ _ => (Q _ _).bulk⟩

private lemma minted_total :
    (mint w φ b nn sm).total ≤ Emb.mean qbar w.s.val :=
  (w.s.press φ).total.tsum_eq.trans_le (w.s.mean_press_le φ)

private lemma minted_here
    (M : Option Nat.Primes → ℝ) (h : ∀ v : Emb qbar, w.s v ≤ M v.base)
    (p σ) : (mint w φ b nn sm).a p σ ≤ M p :=
  have every (v : Emb K) : w.s.press φ v ≤ M v.base := by
    obtain ⟨u, rfl⟩ := Emb.comap_surjective φ v
    exact (w.s.press_le _ _).trans (h u)
  every (Emb.ofCompleted p σ)

end Field

private lemma cast_size (t : ℕ) : 1 ≤ (size t : ℝ) :=
  Nat.one_le_cast.mpr (Nat.succ_le_of_lt (by unfold size; positivity))

public theorem strongHeight_holds : Principle → Strong := by
  intro L
  refine ⟨?_, ?_⟩
  · intros
    exact all_reeds L _ ‹FitArc ..› _ ‹_ ∣ _›
  intro A I _ _ _ _ m B
  obtain ⟨z, ⟨Nz, Tz, _, _, costz⟩, paints⟩ := pigments L m B
  refine ⟨⟨Tz, fun M => exp (-max 0 (Nz * (1 + M))), fun _ => exp_pos _,
    fun _ => exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left ..))⟩, ?_⟩
  intro V t
  obtain ⟨w, ⟨N, T, H, hn, cost⟩, paid⟩ := paints V
  let base (M : ℝ) := max 1 (N * (1 + M))
  have base_one (M) : 1 ≤ base M := le_max_left ..
  let C := max N (2 * size t)
  refine ⟨⟨T, fun M => exp (-base M), fun _ => exp_pos _, C,
    fun M => size t * base M, fun M => mul_pos (zero_lt_one.trans_le (cast_size t))
      (zero_lt_one.trans_le (base_one M)), fun _ => H, fun _ => hn⟩,
    fun a good => ?_⟩
  obtain ⟨zeq, lit⟩ := paid a
  obtain ⟨f, sale⟩ := meter (lit good) t
  obtain ⟨S, desc⟩ := a.descent (L.motion m) V
  obtain ⟨b, nn, sm, top⟩ := f.2.envelope
  refine ⟨⟨S, f.1, max (b none) f.1, (nn _).trans (le_max_left ..)⟩, ?_, ?_, ?_⟩
  · intro K _ _ φ ext
    obtain ⟨read, on⟩ := desc φ ext
    refine ⟨mint (w a) φ b nn sm, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · exact fun j _ r hx => read j _ r hx
    · intro D X _ _ g hg
      refine ⟨on hg, minted (sale hg) (on hg) top ?_⟩
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (le_max_right ..)
    · exact minted_total.trans ((cost a).1.cost.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_max_left ..)) (zero_le_one.trans (a.load_one _))))
    · intro straight p σ
      exact minted_here (fun v => H a.b * a.strain v) ((cost a).2.1 straight) p σ
    · intro σ M box
      exact ((w a).s.press_le_comp (p := none) φ σ).trans
        (((cost a).2.2 σ M box).trans ((le_max_right ..).trans
          (le_mul_of_one_le_left (zero_le_one.trans (base_one M)) (cast_size t))))
  · intro σ M₀ M pre box s y hs ny hy
    have k := ((cost a).2.2 σ M box).trans (le_max_right 1 _)
    refine open_bill (lit good) sale
      (hs.trans_le (exp_le_exp.mpr (neg_le_neg k))) ny
      (hy.trans_le (exp_le_exp.mpr (neg_le_neg ?_)))
      k (base_one M) ((top _).trans (le_max_left ..)) (le_max_right ..)
    rw [zeq]
    exact ((costz a).2.2 σ M₀ pre).trans (le_max_right ..)
  · intro still D X _ _ g hg
    exact a.knot_still (L.motion m) still hg

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
