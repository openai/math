module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Entropy
import OAI.NumberTheory.Transcendence.Schanuel.Register.CarryEntropy
import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.LatticeCode
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Carry

/-!
# Entropy bounds under a change of basis

Carry estimates bound the errors in the transformed phase and step.
The midpoint inequality then controls the discrepancy between the two
deck actions on near-optimal states.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed

open StateSpace Circuit Return CAT DigitPhase
open scoped MatrixGroups

lemma cut_digital (n a b : ℕ) (h : n = a + b) :
    Digital (Bits.cut a b (n := n)) where
  zero := Bits.cut_zero a
  add f g := by
    apply drift_bit 0 1
    intro x
    obtain ⟨⟨p,r⟩, hp⟩ := (Bits.chart a b h).symm.surjective (f x)
    obtain ⟨⟨q,s⟩, hq⟩ := (Bits.chart a b h).symm.surjective (g x)
    have he (z) : Bits.cut a b z = (Bits.chart a b h z).2 := rfl
    rw [← hp, ← hq, Bits.chart_symm_add]
    cases p.carry q <;> simp [he]

/-- Cf `Readout.dist_run_read_sq_le` for the same idea in an earlier setting. -/
lemma drift_read (A : StateSpace) {X Y : Type} [Alphabet X] [AddCommGroup Y]
    (f : X → Y) (σ : Equiv.Perm X) {B} (g : Y → Y)
    (h : Drift (f ∘ σ) (g ∘ f) B) :
    dist (run σ (A.read f 1)) (A.read f 1) ≤ 2 * √B := by
  have e := A.run_read σ (f ∘ σ) zero_le_one
  rw [show (f ∘ σ) ∘ σ.symm = f by ext; simp] at e
  conv_lhs => arg 2; rw [← e]
  rw [dist_run]
  let d (x : X) := f (σ x) - g (f x)
  rw [← zero_add (2 * _), ← Real.sqrt_zero]
  apply PhaseTest.dist_joint _ (t := fun x => (f x, d x)) .fst
  · intro x y r
    simpa [d] using congrArg (fun p : Y × Y => p.2 + g p.1) r
  · rw [add_zero]; exact (shannon_equiv σ f).ge
  · exact (shannon_pair_le f d).trans (add_le_add le_rfl h)

/-- Cf the analogous `Readout.read_snd`. -/
lemma read_snd (A : StateSpace) (X Y : Type) [Alphabet X] [Alphabet Y] :
    A.read (Prod.snd : X × Y → Y) 1 = A.anchor X 0 ⊠ A.anchor Y 1 := by
  let u (_ : X) := ()
  have eu : A.read u 1 = A.anchor X 0 := by
    rw [← A.read_zero u, ← dist_eq_zero]
    apply sq_eq_zero_iff.mp
    rw [A.dist_read_sq _ zero_le_one (le_refl 0)]
    simp [u]
  rw [← eu, ← A.read_id Y zero_le_one, ← A.read_pair _ _ zero_le_one, ← dist_eq_zero]
  have h : Refines Prod.snd (Prod.map u (@id Y)) := fun _ _ e => Prod.ext rfl e
  apply sq_eq_zero_iff.mp
  rw [A.dist_read_of_refines h zero_le_one,
    shannon_eq h (fun _ _ e => congrArg (Prod.snd (α := Unit)) e), sub_self, mul_zero]

namespace ThetaScale
variable {C₀ : ℝ} (F : ThetaScale C₀)

def highBit : Bits F.n → Bits F.hi := Bits.cut F.lo F.hi
def score : Line F.n → Line F.hi := Line.cut F.lo F.hi

lemma step_eq : F.step = F.A.read F.score 1 := by
  rw [step, DigitPhase.step, ← read_snd, F.A.run_read _ _ zero_le_one]
  rfl

lemma score_entropy : shannon F.score = width (Line F.hi) :=
  (shannon_equiv (Line.chart _ _ F.split) Prod.snd).trans (shannon_snd _ _)

lemma digital_high : Digital F.highBit := cut_digital _ _ _ F.split

theorem step_motion (γ : SL(2, ℤ)) :
    dist (run (motion F.n γ) F.step) F.step ≤ 2 * √(motionCost γ) := by
  rw [F.step_eq]
  exact drift_read _ _ _ (motion F.hi γ) (F.digital_high.motion_drift γ)

private lemma step₂_eq : F.step₂ = F.A.read (fourfold F.highBit) 1 := by
  rw [step₂, F.step_eq, ← F.A.read_pair _ _ zero_le_one]
  rfl

private lemma cost_28 : 2 * √28 ≤ 12 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt]; norm_num; norm_num

private lemma step_jitter (g : Deck) :
    dist (run (jitter F.n g) F.step₂) F.step₂ ≤ 12 := by
  rw [step₂_eq]
  refine (drift_read _ _ _ id ?_).trans cost_28
  exact (F.digital_high.fourfold (jitter_drift g)).mono (by norm_num)

private lemma step_basis :
    dist (run (basisPerm F.n) F.step₂) F.step₂ ≤ 12 := by
  rw [step₂_eq]
  refine (drift_read _ _ _ (butterfly _) ?_).trans cost_28
  exact (F.digital_high.basis_perm (fun x => x)).mono (by norm_num)

/-! ### Low digits and queries -/

def fractional (x : Bits F.n) : ℝ := (x.cut 0 F.lo).frac

lemma fractional_mem (x) : F.fractional x ∈ Set.Ico 0 1 := Bits.frac_mem _

lemma lo_le : F.lo ≤ F.n := by have := F.split; omega

lemma digital_fractional : Digital F.fractional where
  zero := by simp [fractional]
  add f g := by
    apply drift_bit 0 (-1)
    intro x
    simp only [fractional, Bits.cut_zero_eq_low F.lo_le, map_add]
    rcases Bits.frac_add (Bits.low F.lo_le (f x)) (Bits.low F.lo_le (g x)) with h|h
    · exact .inl (by linarith)
    · exact .inr (by linarith)

lemma ask_eq (v y) :
    F.ask v y = F.fractional y.1 + v * F.fractional y.2 := rfl

lemma norm_fractional (x) : ‖(F.fractional x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (F.fractional_mem x).1]
  exact (F.fractional_mem x).2.le

lemma ask_norm (v y) : ‖F.ask v y‖ ≤ 1 + ‖v‖ := by
  rw [F.ask_eq]
  refine (norm_add_le ..).trans (add_le_add (F.norm_fractional _) ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_fractional _)

lemma ask_norm' {v} (hv : ‖v‖ ≤ 4) (y) : ‖F.ask v y‖ ≤ 5 :=
  (F.ask_norm v y).trans (by linarith)

lemma ask_dist (v w y) : dist (F.ask v y) (F.ask w y) ≤ dist v w := by
  rw [F.ask_eq, F.ask_eq, dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm]
  exact mul_le_of_le_one_right dist_nonneg (F.norm_fractional _)

private def query (v : ℂ) : ℝ × ℝ →+ ℂ where
  toFun p := p.1 + v * p.2
  map_zero' := by simp
  map_add' := by intros; simp; ring

private lemma pay_transfer {X : Type} [Alphabet X] {x : F.A X} (hx : Lower 0 x)
    (σ : Equiv.Perm X) (f : X → ℂ) (hf : ∀ y, ‖f y‖ ≤ 5)
    (g : X → ℂ) (hg : ∀ y, ‖g y‖ ≤ 10)
    (h : Drift (f ∘ σ) g 28)
    (hm : 42 ≤ F.m)
    (hp : F.T.pay x g ≤ 2 * F.m) :
    F.T.pay (run σ x) f ≤ 4 * F.m := by
  rw [F.T.pay_run]
  let e : X → ℂ := (f ∘ σ) - g
  rw [show (fun y => f (σ y)) = e + g from (sub_add_cancel _ _).symm]
  refine (F.T.pay_add ..).trans ?_
  have he (y) : ‖e y‖ ≤ 15 := (norm_sub_le ..).trans
    ((add_le_add (hf _) (hg _)).trans (by norm_num))
  have h' : 2 * √(shannon e) ≤ 12 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans cost_28
  linarith [F.T.pay_lower_le hx he]

variable [ControlLaw]

omit [ControlLaw] in
private lemma dist_transfer (hm : 42 ≤ F.m) {v} {x : F.A (Line F.n)} (hx : F.NearOptimal v x)
    (σ : Equiv.Perm (LinePair F.n)) (hs : dist (run σ F.step₂) F.step₂ ≤ 12) :
    dist (run σ (x ⊠ x)) F.step₂ ≤ F.R₂ + 4 * F.m := by
  refine (dist_triangle _ (run σ F.step₂) _).trans ?_
  rw [dist_run]
  linarith [F.pair_dist_le hx.dist_le hx.dist_le]

theorem nearOptimal_jitter (hm : 42 ≤ F.m) {v} (hv : ‖v‖ ≤ 4)
    {x : F.A (Line F.n)} (hx : F.NearOptimal v x) (g : Deck) :
    F.PairNearOptimal v v (run (jitter F.n g) (x ⊠ x)) := by
  have l : Lower 0 (x ⊠ x) := Lower.pack hx.lower hx.lower
  have h := (F.digital_fractional.fourfold (jitter_drift (n := F.n) g)).mono
    (show (4:ℝ) * (1 + 6) ≤ 28 by norm_num)
  have n (y) : ‖F.ask v y‖ ≤ 10 := (F.ask_norm' hv y).trans (by norm_num)
  refine ⟨l.run _, ?_, ?_, F.dist_transfer hm hx _ (F.step_jitter g)⟩
  · apply F.pay_transfer l _ _ (fun _ => F.ask_norm' hv _) (fun y => F.ask v y.1)
      (fun _ => n _) (h.fst.map (query v)) hm
    rw [F.T.pay_left]; linarith [hx.pay]
  · apply F.pay_transfer l _ _ (fun _ => F.ask_norm' hv _) (fun y => F.ask v y.2)
      (fun _ => n _) (h.snd.map (query v)) hm
    rw [F.T.pay_right]; linarith [hx.pay]

theorem nearOptimal_basis (hm : 42 ≤ F.m)
    {x : F.A (Line F.n)} (hx : F.NearOptimal Complex.I x) :
    F.PairNearOptimal (-Complex.I) Complex.I (run (basisPerm F.n) (x ⊠ x)) := by
  have l : Lower 0 (x ⊠ x) := Lower.pack hx.lower hx.lower
  have h := (F.digital_fractional.basis_perm (fun x => x)).mono
    (show (16 : ℝ) ≤ 28 by norm_num)
  let a (y : LinePair F.n) := F.ask Complex.I y.1
  let b (y : LinePair F.n) := F.ask Complex.I y.2
  have ni : ‖Complex.I‖ ≤ 4 := by norm_num
  have n (u : ℂ) (hu : ‖u‖ = 1) (y) : ‖(a + u • b) y‖ ≤ 10 := by
    change ‖a y + u * b y‖ ≤ _
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, hu, one_mul]
    exact (add_le_add (F.ask_norm' ni _) (F.ask_norm' ni _)).trans (by norm_num)
  have p (u : ℂ) (hu : ‖u‖ = 1) : F.T.pay (x ⊠ x) (a + u • b) ≤ 2 * F.m := by
    rw [two_mul]
    refine (F.T.pay_add ..).trans (add_le_add ?_ ((F.T.pay_unit _ _ hu.le).trans ?_))
    · unfold a; rw [F.T.pay_left]; exact hx.pay
    · unfold b; rw [F.T.pay_right]; exact hx.pay
  refine ⟨l.run _, ?_, ?_, F.dist_transfer hm hx _ F.step_basis⟩
  · have nn : ‖-Complex.I‖ = 1 := by simp
    have nn' : ‖-Complex.I‖ ≤ 4 := by norm_num
    apply F.pay_transfer l _ _ (fun _ => F.ask_norm' nn' _) _ (n _ nn) _ hm (p _ nn)
    refine (h.fst.map (query (-Complex.I))).via_eq ?_
    intro y
    apply congrArg (fun z => F.ask (-Complex.I) (basisPerm F.n y).1 - z)
    simp [a, b, ask_eq, query, butterfly_apply, fourfold, twofold]
    linear_combination -(F.fractional y.2.2 : ℂ) * Complex.I_sq
  · apply F.pay_transfer l _ _ (fun _ => F.ask_norm' ni _) _ (n _ Complex.norm_I)
      _ hm (p _ Complex.norm_I)
    refine (h.snd.map (query Complex.I)).via_eq ?_
    intro y
    apply congrArg (fun z => F.ask Complex.I (basisPerm F.n y).2 - z)
    simp [a, b, ask_eq, query, butterfly_apply, fourfold, twofold]
    linear_combination (F.fractional y.2.2 : ℂ) * Complex.I_sq

end ThetaScale

namespace ThetaScale

variable {C₀ : ℝ} (F : ThetaScale C₀)

def braid (x : F.A (Line F.n)) : F.A (PairBus F.n) :=
  run (pairEquiv _) (run (basisPerm _) (x ⊠ x))

lemma dist_braid (x y) : dist (F.braid x) (F.braid y) ≤ 2 * dist x y := by
  rw [braid, braid, dist_run, dist_run, two_mul]
  exact dist_pack_le ..

lemma braid_chord (x y t) :
    F.braid (chord x y t) = chord (F.braid x) (F.braid y) t := by
  unfold braid
  rw [← chord_pack, run_chord, run_chord]

lemma braid_wMap : WMap F.braid := by
  have h : WMap (fun x : F.A (Line F.n) => x ⊠ x) :=
    ⟨continuous_pack.comp (continuous_id.prodMk continuous_id),
      fun u v h => PreservesInterpolation.wMap_pack.map u u v h⟩
  exact (PreservesInterpolation.wMap_run _).comp ((PreservesInterpolation.wMap_run _).comp h)

variable [ControlLaw] [DigitPhase.Facts]

theorem braid_spin (hm : 42 ≤ F.m) {v} (hv : ‖v‖ ≤ 4) {x} (hx : F.NearOptimal v x)
    (g : Deck) :
    dist (run (spin F.n Unit (cayley g)) (F.braid x))
      (F.braid (run (motion F.n g) x)) ≤ 200 * F.loss := by
  have e : (basisPerm F.n ⨟ (pairEquiv F.n ⨟ spin F.n Unit (cayley g)) : LinePair F.n ⇝ PairBus F.n) =
      jitter F.n g ⨟ (couple F.n g ⨟ (basisPerm F.n ⨟ pairEquiv F.n)) := by
    refine Equiv.ext fun y => ?_
    change spin _ Unit _ (pairEquiv _ (basisPerm F.n y)) =
      pairEquiv _ (basisPerm _ (couple _ g (jitter _ g y)))
    rw [jitter_eq, pairEquiv_wing]
  have p : run (motion F.n g) x ⊠ run (motion F.n g) x =
      run (couple F.n g) (x ⊠ x) := (run_par (motion F.n g) (motion F.n g) x x).symm
  rw [braid, braid, p, ← run_seq, ← run_seq, e, run_seq, run_seq, run_seq,
    dist_run, dist_run, dist_run]
  exact (F.nearOptimal_jitter hm hv hx g).close (hx.pair hx) hv hv

theorem braid_brush (hm : 42 ≤ F.m) {v} (hv : ‖v‖ ≤ 4) {x} (hx : F.NearOptimal v x)
    (p : BoundaryRotation Deck) :
    dist (p.run (fun g => run (spin F.n Unit (cayley g))) (F.braid x))
      (F.braid (p.run (fun g => run (motion F.n g)) x)) ≤ 200 * F.loss := by
  let u := p.boundary (fun g => run (motion F.n g)) x
  let b : C(Circle, F.A (PairBus F.n)) :=
    ⟨_, F.braid_wMap.continuous.comp u.continuous⟩
  rw [BoundaryRotation.run, BoundaryRotation.run, F.braid_wMap.map u b (fun _ => rfl)]
  refine (lipschitz_wCenter.dist_le_mul ..).trans ?_
  rw [NNReal.coe_one, one_mul]
  refine (ContinuousMap.dist_le (by linarith [F.loss₀])).mpr fun z => ?_
  change dist _ (F.braid (u z)) ≤ _
  dsimp only [u]
  rw [BoundaryRotation.boundary_apply, BoundaryRotation.boundary_apply, F.braid_chord]
  refine (dist_chord_le ..).trans ?_
  rw [dist_self, mul_zero, zero_add]
  exact (mul_le_of_le_one_left dist_nonneg (p.a z).2.2).trans (F.braid_spin hm hv hx _)

end ThetaScale

theorem ThetaTransport.of_estimates [StateSpace.Facts] [DigitPhase.Facts] (h : SingleReturn) : ThetaTransport := by
  intro C₀ hC₀ S hS
  obtain ⟨C, hC, e⟩ := h C₀ hC₀ S hS
  obtain ⟨B, hB, s⟩ := ThetaScale.spark_nearOptimal C₀
  refine ⟨200 + B + 2 * C, by linarith, ?_⟩
  intro F hr
  obtain ⟨x, hx⟩ := e F (hr.mono (by linarith))
  have hm : 42 ≤ F.m := by linarith [hr.m]
  refine ⟨fun a => F.braid (x a), ?_, ?_⟩
  · specialize s F (by linarith [hr.m])
    have n := (s false).pair (s true)
    rw [twist_true, twist_false, Complex.conj_I] at n
    dsimp only
    rw [ThetaScale.seed, ThetaScale.braid, dist_run]
    refine (n.close (F.nearOptimal_basis hm (hx.nearOptimal regionI)) (by norm_num) (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) F.loss₀.le
  · intro ε a b p r
    refine (dist_triangle ..).trans
      ((add_le_add (F.braid_brush hm a.2.1 (hx.nearOptimal a) p) ((F.dist_braid ..).trans
        (mul_le_mul_of_nonneg_left (hx.transport r) (by norm_num)))).trans ?_)
    have g := mul_nonneg (eps_nonneg r) F.R₀.le
    have hb : 0 ≤ B := by linarith
    linarith only [g, mul_nonneg hb (add_nonneg F.loss₀.le g)]
