module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Light
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.LimitStatistics
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Band
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedDigitsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.SiteConditioningProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Entropy
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustnessProof
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.SimultaneousProducts
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TransverseSquaresProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.TensorSplittingProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace


public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Real Equiv DigitWindows RetainedCoordinates Bins LimitStatistics OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Alphabet

section

variable [Digit] {I X Y A : Type} [Fintype I] [Alphabet X] [Alphabet Y]
  {K : Region} (m : X ≃ Columns I K × A) (e : Y ≃ Columns I K)
  (p : Perm (X × Y)) (c : ℤ)

lemma fair_seeHot : Fair (seeHot (X := X) K e c) :=
  fair_id.prod (fair_snd.comp (fair_equiv (cutExt K e c)))

variable {m e p} [DecidableEq I] {N : ℕ}

-- Compatibility
lemma focusHead (hp : Made true K m e p N) : Glint K e p N c :=
  SiteConditioning.lit c hp

end

theorem heat : Heat :=
  fun hp c => SiteConditioning.lit c hp

section Scalars

@[expose] def margin (d N : ℕ) : ℝ := d * (4 * (N : ℝ) * d + N + 8)

lemma margin_nonneg (d N : ℕ) : 0 ≤ margin d N := by
  unfold margin
  positivity

lemma margin_fits (d N : ℕ) : d * (N : ℝ) ≤ margin d N := by
  unfold margin
  gcongr
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by norm_num))

lemma toll_fits [Digit] {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) (h : M.det ≠ 0) {N : ℕ} (hn : M.det.natAbs ≤ N) (d : ℕ) :
    toll d (level M) ≤ margin d N := by
  have a : Digit.val ^ level M ≤ N :=
    le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr h) pow_padicValNat_dvd) hn
  have : 0 < Digit.val := Digit.prime.pos
  unfold toll
  rw [← Real.log_pow]
  exact le_trans (mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans
    (by exact_mod_cast a)) (by positivity)) (margin_fits d N)

lemma unit_convert (F : ThermalInput) (n : ℕ) :
    √(2 ^ n / 2) * F.k = F.unit n := by
  have := F.k_pos
  apply (sq_eq_sq₀ (by positivity) (F.unit_pos _).le).mp
  rw [mul_pow, sq_sqrt (by positivity), F.unit_sq]
  ring

lemma err_convert (F : ThermalInput) (hk : 1 < F.k) (d N n : ℕ) (v : ℝ) :
    idealErr d N F.k n v = 4 * (F.unit n * v * √(margin d N)) := by
  rw [idealErr_eq, idealFrac, idealConst, ← margin, uMac_convert hk, unit_convert]
  have := (Real.sqrt_pos.mpr (Real.log_pos hk)).ne'
  field_simp

end Scalars

section

variable [Digit] {X Y : Type} [Alphabet X] [Alphabet Y]

omit [Alphabet Y] in
lemma cost_perm (f : X → Y) (p : Perm X) :
    cost f (f ∘ p.symm) = 2 * entropyCost f p := by
  rw [two_mul, cost]
  congr 1
  exact SiteConditioning.symmetry f p.symm

variable [OperatorBounds] [NegligiblePermutation] (F : ThermalInput) [Fact (FlagTests.FlagTemplateLaws F.C)] (n : ℕ)

lemma perm_entropy {f : X → Y} (hf : Fair f) (p : Perm X) {v : ℝ} (hv : 0 ≤ v) :
    let z := F.flashStat n f 0 v
    (F.unit n * v) ^ 2 * (2 * entropyCost f p) ≤
      dist z (run ((F.sites n).embed p) z) ^ 2 := by
  dsimp only
  rw [F.run_flashStat _ _ _ le_rfl hv, mul_pow, ← cost_perm]
  simpa only [sub_zero, Function.comp_def] using entropy_flashStat F n hf
    (hf.comp (fair_equiv p.symm)) le_rfl hv

end

section

variable [Digit] {I X Y A : Type} [Fintype I] [Alphabet X] [Alphabet Y]
  {K : Region} {m : X ≃ Columns I K × A} {e : Y ≃ Columns I K}
  {p : Perm (X × Y)} {N : ℕ}

lemma hot_margin [DecidableEq I] (hp : Made true K m e p N) (c : ℤ) :
    length I true K c ≤ entropyCost (seeHot K e c) p + margin (Nat.card I) N := by
  rcases Nat.eq_zero_or_pos (Nat.card I) with h|h
  · have h0 : length I true K c = 0 := by rw [length, Region.width_columns, h]; simp
    rw [h0]
    exact add_nonneg (entropyCost_nonneg ..) (margin_nonneg ..)
  rw [entropyCost_forward, ← sub_le_iff_le_add']
  refine ((heat hp c).rate (fun x => seeHot K e c (p x)) (by
    intro _ _ h; exact (Prod.mk.inj h).1)).2.trans
    ((Real.log_le_self ?_).trans ((le_mul_of_one_le_left (by positivity) ?_).trans
      (margin_fits ..)))
  · positivity
  · exact_mod_cast (Nat.succ_le_of_lt h)

end

private lemma heat_sq {cost margin w U a r : ℝ} (hw : w ≤ cost + margin)
    (hm : 0 ≤ margin) (hu : 0 ≤ U) (hr : 0 ≤ r) (ha : a ^ 2 = U ^ 2 * w)
    (h : U ^ 2 * (2 * cost) ≤ r ^ 2) :
    √2 * a ≤ r + 4 * (U * √margin) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by norm_num), ha, add_sq, mul_pow 4, mul_pow U,
    sq_sqrt hm]
  linarith only [h, mul_le_mul_of_nonneg_left hw (sq_nonneg U),
    mul_nonneg (sq_nonneg U) hm, mul_nonneg hr (mul_nonneg hu (sqrt_nonneg margin))]

private lemma tr_loss {a b r s m : ℝ} (ha : a ≤ b + m) (hm : 0 ≤ m)
    (hr : r ≤ s + 2 * m) (he : √2 * b = r) :
    √2 * a ≤ s + 4 * m := by
  have t : √2 ≤ 2 := by rw [sqrt_le_iff]; norm_num
  linarith only [hr, he, mul_le_mul_of_nonneg_left ha (sqrt_nonneg 2),
    mul_le_mul_of_nonneg_right t hm]

section

variable (F : ThermalInput) (n : ℕ)
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [OperatorBounds]

/-- Displacement at the joint page. -/
@[expose] def drift (p : Perm (X × Y)) (x : Hall F.C (F.page n X)) (y : Hall F.C (F.page n Y)) :=
  let z := run ((F.sites n).zip X Y) (x ⊠ y)
  dist z (run ((F.sites n).embed p) z)

lemma drift_lip (p : Perm (X × Y)) (x : Hall F.C (F.page n X)) (y y' : Hall F.C (F.page n Y)) :
    drift F n p x y ≤ drift F n p x y' + 2 * dist y y' := by
  let z a := run ((F.sites n).zip X Y) (x ⊠ a)
  let g := (F.sites n).embed p
  refine (dist_triangle4 _ (z y') (run g (z y')) _).trans ?_
  change dist (z y) _ + _ + dist _ (run g (z y)) ≤ _
  rw [dist_run g, dist_comm (z y') (z y), dist_run, dist_pack_left, two_mul,
    add_comm (dist y y') (dist (z y') _), add_assoc]
  exact le_rfl

variable [Fact (FlagTests.FlagTemplateLaws F.C)]

lemma anchor_eq (M : Safe F.C.mood) (hot : Bool) (v : ℝ) :
    anchor F M hot v = F.C.ghz M 0 (cond hot (F.k * v) 0) := by
  cases hot
  · exact (F.C.jarLeague.ghz_zero _).symm
  · rfl

lemma drift_upper (p : Perm (X × Y)) (y : Hall F.C (F.page n Y)) (hot : Bool) (v : ℝ) :
    drift F n p (anchor F _ hot v) y ≤ 2 * dist (anchor F _ hot v) y := by
  suffices h : drift F n p (anchor F _ hot v) (anchor F _ hot v) = 0 by
    simpa only [h, zero_add, dist_comm y] using drift_lip F n p (anchor F _ hot v) y
      (anchor F _ hot v)
  have l := F.C.jarLeague
  have a := F.warm_page n X
  have b := F.warm_page n Y
  rw [anchor_eq, anchor_eq, drift, l.pack_ghz a b]
  rw [Sites.zip, Sites.embed, l.run_ghz _ (a.pair b),
    l.run_ghz _ (F.warm_page n (X × Y)), dist_self]

lemma leg_sq [Digit] {I : Type} [Fintype I] (K : Region)
    (e : Y ≃ Columns I K) (c : ℤ) (hot : Bool) {v : ℝ} (hv : 0 ≤ v) :
    dist (anchor F _ hot v) (F.stepRead n (cutExt K e c) 0 v) ^ 2 =
      (F.unit n * v) ^ 2 * length I hot K c := by
  cases hot
  · rw [anchor_false, F.stepRead_sq_zero _ _ le_rfl hv, length, Bool.cond_false]
    ring
  · rw [anchor_true, ← F.stepRead_diag n (cutExt K e c),
      F.stepRead_sq _ _ hv hv le_rfl hv, length, Bool.cond_true]
    ring

end

section

variable [Digit] {I X Y A : Type} [Fintype I] [Alphabet X] [Alphabet Y]
  (F : ThermalInput) (n : ℕ) {K : Region} {m : X ≃ Columns I K × A}
  {e : Y ≃ Columns I K} {p : Perm (X × Y)} {N : ℕ}

lemma drift_hot [DecidableEq I] [OperatorBounds] [NegligiblePermutation] [Fact (FlagTests.FlagTemplateLaws F.C)] (hk : 1 < F.k)
    (hp : Made true K m e p N) (c : ℤ) {v : ℝ} (hv : 0 ≤ v) :
    let x := F.stepRead n (cutExt K e c) 0 v
    √2 * dist (anchor F _ true v) x ≤ drift F n p (anchor F _ true v) x +
      idealErr (Nat.card I) N F.k n v := by
  intro x
  have hz : F.flashStat n (seeHot K e c) 0 v =
      run ((F.sites n).zip X Y) (anchor F _ true v ⊠ x) := by
    unfold x
    rw [F.stepRead_flash _ _ le_rfl hv, anchor_true, ← F.flashStat_id _ le_rfl hv,
      ← F.flashStat_pair _ _ _ le_rfl hv]
    rfl
  rw [err_convert F hk]
  refine heat_sq (hot_margin hp c) (margin_nonneg ..) (mul_nonneg (F.unit_pos _).le hv)
    dist_nonneg (leg_sq F n K e c true hv) ?_
  rw [drift, ← hz]
  exact perm_entropy F n (fair_seeHot ..) p hv

lemma drift_cold [DecidableEq I] [Heats] [Fact (FlagTests.FlagTemplateLaws F.C)] (hk : 1 < F.k)
    (hp : Made false K m e p N) (c : ℤ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    let x := F.stepRead n (cutExt K e c) u v
    √2 * dist (hallO _ _) x ≤ drift F n p (hallO _ _) x +
      idealErr (Nat.card I) N F.k n v := by
  intro x
  have pv := hu.trans hv
  have pu := mul_nonneg (F.unit_pos n).le pv
  obtain ⟨M,hn,hd,hc⟩ := hp
  change CrossCold .. at hc
  have fact := theorem_retainedCoordinates K I
  have hs := fact.independent hc (fact.image _ hn _ le_rfl)
  have h := Heats.heating F.C (F.sites n) F.allows_digit F.C.jarLeague K e c
    (level M) (F.k_mul_nonneg hu) (F.k_mono hv)
  let y := strip F.C (F.sites n) K e c (level M) (F.k * u) (F.k * v)
  have loss : dist y x ≤ F.unit n * v * √(margin (Nat.card I) N) := by
    rw [dist_comm]
    refine h.loss.trans ?_
    rw [F.sites_v, ← mul_assoc _ F.k, unit_convert]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (toll_fits _ hn hd _)) pu
  have he : √2 * dist (hallO _ _) y = drift F n p (hallO _ _) y := by
    apply (sq_eq_sq₀ (by positivity) dist_nonneg).mp
    rw [mul_pow, sq_sqrt (by norm_num)]
    have h1 := ((h.exact_split X p hs).chord_sq 1).symm
    rw [chord_one, chord_one, show ((1 : unitInterval) : ℝ) = 1 by rfl, one_pow, one_mul] at h1
    exact h1
  rw [err_convert F hk]
  refine tr_loss ?_ (mul_nonneg pu (sqrt_nonneg _)) ?_ he
  · exact (dist_triangle _ y _).trans (add_le_add le_rfl loss)
  · exact (drift_lip _ _ _ _ y x).trans (by gcongr)

lemma drift_made [DecidableEq I] [Heats] [NegligiblePermutation] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (hk : 1 < F.k) {hot : Bool} (hp : Made hot K m e p N) (c : ℤ) {u v : ℝ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hz : hot = true → u = 0) :
    let x := F.stepRead n (cutExt K e c) u v
    √2 * dist (anchor F _ hot v) x ≤ drift F n p (anchor F _ hot v) x +
      idealErr (Nat.card I) N F.k n v := by
  cases hot
  · exact drift_cold F n hk hp c hu hv
  · rw [hz rfl]
    exact drift_hot F n hk hp c (hu.trans hv)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison


namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Real Equiv RetainedCoordinates LimitStatistics OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Rect (shift)
open scoped Alphabet

section Sector

variable {ι : Type} [OperatorBounds] {C : PriceSystem ι} {X S D : Safe C.mood}

lemma noSector
    (p : ∀ i, Perm (X i)) (x : Hall C X) :
    dist (x ⊠ hallO C S) (run (AdmissibleGate.perm (fun i => (p i).prodCongr (.refl _)))
      (x ⊠ hallO C S)) = dist x (run (AdmissibleGate.perm p) x) := by
  rw [← AdmissibleGate.PermTrace.perm_par, ← AdmissibleGate.PermTrace.perm_idG, run_par,
    run_id, dist_pack_right]

lemma twoSector
    (α : Bool → ∀ i, Perm (X i))
    (β : ∀ i, Perm (X i × S i)) (e : ∀ i, S i ≃ Bool × D i)
    (h : ∀ i a s, β i (a,s) = (α (e i s).1 i a, s)) (x : Hall C X) :
    dist (x ⊠ hallO C S) (run (AdmissibleGate.perm β) (x ⊠ hallO C S)) ^ 2 =
      (dist x (run (AdmissibleGate.perm (α false)) x) ^ 2 +
        dist x (run (AdmissibleGate.perm (α true)) x) ^ 2) / 2 := by
  let Y := X ◇ D
  let e' (i) := (e i).trans (boolProdEquivSum _)
  let t := TensorSplitting.diptych (X := X) (S := S) (D := D) (Y := Y) e'
  let p (b i) : Perm (Y i) := (α b i).prodCongr (.refl _)
  let a i := Equiv.refl (Y i)
  have comm : (AdmissibleGate.perm β ⨟ AdmissibleGate.perm (t a a) : X ◇ S ⇝ Y.sum Y) =
      AdmissibleGate.perm (t (p false) (p true)) := by
    hatch!
    rintro i ⟨x,s⟩
    rw [trans_apply, h]
    simp only [t, TensorSplitting.diptych, trans_apply, prodCongr_apply, e', Prod.map_apply]
    rcases e i s with ⟨_|_,d⟩ <;> rfl
  have k := TransverseComparison.Claim.of_prerequisites (CentroidCosts.JointClaim.of_prerequisites inferInstance)
  rw [← dist_run (AdmissibleGate.perm (t a a) : X ◇ S ⇝ Y.sum Y), ← run_seq, comm]
  dsimp only [t, a, p]
  rw [TensorSplitting.small k, TensorSplitting.small k, Zone.dist_sq_plus, Zone.ratio_half,
    ← AdmissibleGate.PermTrace.perm_idG, run_id, noSector, noSector]
  ring

end Sector

section

variable [OperatorBounds] (F : ThermalInput) (n : ℕ) {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma drift_unzipped (x : Hall F.C (F.page n X)) (y : Hall F.C (F.page n Y)) (σ : Perm (X × Y)) :
    dist (x ⊠ y) (run (AdmissibleGate.perm (pageBoth (pageLen F.B n) σ)) (x ⊠ y)) = drift F n σ x y := by
  rw [← dist_run ((F.sites n).zip X Y), drift, ← run_seq, ← run_seq]
  congr 2
  hatch!
  intro i z
  rw [trans_apply, pageBoth, trans_apply, trans_apply, apply_symm_apply]
  rfl

lemma paint_mixture {S : Safe F.C.mood}
    {p : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {ok} (hp : Paint F n S p ok) (x : Hall F.C (F.page n X)) (y : Hall F.C (F.page n Y)) :
    ∃ σ : Bool → Perm (X × Y), (∀ b, ok (σ b)) ∧
      shift (AdmissibleGate.perm p) x y (hallO F.C S) ^ 2 =
        (drift F n (σ false) x y ^ 2 + drift F n (σ true) x y ^ 2) / 2 := by
  rw [Rect.shift, Rect.operand]
  rcases hp with ⟨σ,h,hp⟩ | ⟨σ,h,Q,e,hp⟩
  · refine ⟨fun _ => σ, fun _ => h, ?_⟩
    rw [funext hp, noSector, drift_unzipped]
    ring
  · classical
    let fint (i) : Fintype (Q i) := by
      have : Finite (Q i) :=
        Finite.of_surjective ((fun s => (e i s).2) : S i → Q i)
          (fun y => ⟨(e i).symm (false,y), by simp only [apply_symm_apply]⟩)
      exact Fintype.ofFinite _
    have nemp (i) : Nonempty (Q i) := (inferInstance : Nonempty (S i)).map fun s => (e i s).2
    refine ⟨σ,h,?_⟩
    rw [twoSector (D := Safe.mkOf _ Q) (fun b => pageBoth (pageLen F.B n) (σ b)) p e,
      drift_unzipped, drift_unzipped]
    intro i a s
    rw [hp i]
    rfl

lemma shift_le {S : Safe F.C.mood}
    {p : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {ok} (hp : Paint F n S p ok) {x : Hall F.C (F.page n X)} {y : Hall F.C (F.page n Y)}
    {r : ℝ} (h : ∀ σ, ok σ → drift F n σ x y ≤ r) :
    shift (AdmissibleGate.perm p) x y (hallO F.C S) ≤ r := by
  obtain ⟨σ,hs,hw⟩ := paint_mixture F n hp x y
  have h0 (b : Bool) : 0 ≤ drift F n (σ b) x y := dist_nonneg
  apply le_of_sq_le_sq _ ((h0 false).trans (h _ (hs _)))
  have h1 b := pow_le_pow_left₀ (h0 b) (h _ (hs b)) 2
  rw [hw]
  linarith only [h1 true, h1 false]

lemma le_shift {S : Safe F.C.mood}
    {p : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {ok} (hp : Paint F n S p ok) {x : Hall F.C (F.page n X)} {y : Hall F.C (F.page n Y)}
    {r : ℝ} (h : ∀ σ, ok σ → r ≤ drift F n σ x y) :
    r ≤ shift (AdmissibleGate.perm p) x y (hallO F.C S) := by
  obtain ⟨σ,hs,hw⟩ := paint_mixture F n hp x y
  rcases le_total r 0 with hr | hr
  · exact hr.trans dist_nonneg
  apply le_of_sq_le_sq _ (by exact dist_nonneg)
  have h1 b := pow_le_pow_left₀ hr (h _ (hs b)) 2
  rw [hw]
  linarith only [h1 true, h1 false]

end

open Filter _root_.Topology
open scoped unitInterval

section

variable [OperatorBounds] (F : ThermalInput) [Fact (FlagTests.FlagTemplateLaws F.C)] (n : ℕ)
  {X Y L H : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite L] [Nonempty L] [Finite H] [Nonempty H]

lemma anchor_shorten (hot : Bool) {v : ℝ} (hv : 0 ≤ v) (t : I) :
    chord (hallO _ _) (anchor F (F.page n X) hot v) t =
      anchor F _ hot (t * v) := by
  cases hot
  · rw [anchor_false, anchor_false, chord_same]
  · rw [anchor_true, anchor_true, ← F.stepRead_diag n (prodPUnit X).symm,
      F.stepRead_shorten _ _ hv hv, F.stepRead_diag]

lemma anchor_leg (e : Y ≃ L × H) (hot : Bool) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (t : I) :
    dist (anchor F _ hot (t * v)) (F.stepRead n e (t * u) (t * v)) =
      t * dist (anchor F _ hot v) (F.stepRead n e u v) := by
  have a := unitInterval.nonneg t
  cases hot
  · rw [anchor_false, anchor_false, ← F.stepRead_shorten n e hu hv,
      dist_comm, dist_chord_left]
  · have au := mul_nonneg a hu
    have av := mul_nonneg a hv
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg a dist_nonneg)).mp
    rw [anchor_true, anchor_true, ← F.stepRead_diag n e (t*v), ← F.stepRead_diag n e v,
      F.stepRead_sq n e av av au av, mul_pow, F.stepRead_sq n e hv hv hu hv]
    ring

end

section

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {M E S : Safe C.mood}

@[expose] def shortQ (x : Hall C M) (t : I) := chord (hallO _ _) x t

lemma shortQ_zero (t : I) : shortQ (hallO C M) t = hallO C M := chord_same ..

lemma shortQ_pack (x : Hall C M) (y : Hall C E) (t : I) :
    shortQ (x ⊠ y) t = shortQ x t ⊠ shortQ y t := by
  simp only [shortQ, Hall.hallO_pair, chord_pack']

lemma shortQ_run (p : ∀ i, M i ≃ E i) (x : Hall C M) (t : I) :
    shortQ (run (AdmissibleGate.perm p) x) t = run (AdmissibleGate.perm p) (shortQ x t) := by
  rw [shortQ, shortQ, (isometry_run _).map_chord, permQ]

lemma shift_tangent (p : ∀ i, Perm (Rect.ax M E S i))
    (x : Hall C M) (y : Hall C E) :
    Tendsto (fun t => shift (AdmissibleGate.perm p) (shortQ x t) (shortQ y t) (hallO C S) / t)
      (𝓝[>] 0) (𝓝 (Rect.tanShift p x y (hallO C S))) := by
  refine (limit_tangent ..).congr fun t => ?_
  change dist (shortQ _ _) (shortQ _ _) / _ = _
  rw [Rect.operand, shortQ_run, shortQ_pack, shortQ_pack, shortQ_zero]
  rfl

end

lemma tanShift_le [OperatorBounds] {F : ThermalInput} [Fact (FlagTests.FlagTemplateLaws F.C)] {n : ℕ}
    {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {S : Safe F.C.mood} {p : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {ok} (hp : Paint F n S p ok) (hot : Bool) (v : ℝ) (x : Hall F.C (F.page n Y)) :
    Rect.tanShift p (anchor F _ hot v) x (hallO _ _) ≤ 2 * dist (anchor F _ hot v) x :=
  (tangent_le ..).trans (shift_le F n hp fun _ _ => drift_upper ..)

section

variable [Heats] [NegligiblePermutation] [Digit] {ι X Y A : Type} [Fintype ι] [DecidableEq ι]
    [Alphabet X] [Alphabet Y] {F : ThermalInput} [Fact (FlagTests.FlagTemplateLaws F.C)]
    (hk : 1 < F.k)
    {K : Region} {m : X ≃ (ι → Word K) × A} {e : Y ≃ (ι → Word K)}
    {n : ℕ} {S : Safe F.C.mood}
    {p : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {N : ℕ} {hot : Bool}
    (hp : Paint F n S p (fun s => Made hot K m e s N))
    (c : ℤ) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hz : hot = true → u = 0)

include hk hp hu hv hz

lemma shift_made :
    let x := F.stepRead n (cutExt K e c) u v
    √2 * dist (anchor F _ hot v) x ≤
      shift (AdmissibleGate.perm p) (anchor F _ hot v) x (hallO F.C S) +
        idealErr (Nat.card ι) N F.k n v :=
  sub_le_iff_le_add.mp (le_shift F n hp fun _ h =>
    sub_le_iff_le_add.mpr (drift_made F n hk h c hu hv hz))

lemma tanShift_made :
    let x := F.stepRead n (cutExt K e c) u v
    √2 * dist (anchor F _ hot v) x ≤
      Rect.tanShift p (anchor F _ hot v) x (hallO F.C S) +
        idealErr (Nat.card ι) N F.k n v := by
  have := time_neBot
  have h0 := hu.trans hv
  refine ge_of_tendsto ((shift_tangent ..).add_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 0 < (t : ℝ) := ht
  rw [shortQ, anchor_shorten _ _ _ h0, shortQ, F.stepRead_shorten _ _ hu h0,
    div_add' _ _ _ h.ne', le_div_iff₀' h, mul_left_comm,
    ← anchor_leg F n (cutExt K e c) hot hu h0, mul_comm (idealErr ..), ← idealErr_mul]
  exact shift_made hk hp c (mul_nonneg h.le hu) (mul_le_mul_of_nonneg_left hv h.le)
    (fun he => by rw [hz he, mul_zero])

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.LimitStatistics

open Real Filter _root_.Topology

section Limits

variable {ι : Type*} {l : Ultrafilter ι}

-- As for capture_sees, compact interval.
private lemma snap {f g : ι → ℝ} {G : ℝ} (t : Tendsto g l (𝓝 G))
    (h : ∀ᶠ i in (l : Filter ι), f i ∈ Set.Icc 0 (g i)) :
    ∃ D, Tendsto f l (𝓝 D) := by
  have : ∀ᶠ i in (l : Filter ι), f i ∈ Set.Icc 0 (G + 1) := by
    filter_upwards [h, t.eventually_le_const (lt_add_one G)] with i hi hg
    exact ⟨hi.1, hi.2.trans hg⟩
  obtain ⟨d, _, hd⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map f)
    (le_principal_iff.mpr this)
  exact ⟨d, hd⟩

private lemma snap_sqrt {f g : ι → ℝ} (hw : ∃ B, ∀ᶠ i in (l : Filter ι), g i ≤ B)
    (h : ∀ᶠ i in (l : Filter ι), f i = √(g i)) :
    ∃ D, Tendsto f l (𝓝 D) := by
  obtain ⟨B, hb⟩ := hw
  refine snap (tendsto_const_nhds (x := √B)) ?_
  filter_upwards [h,hb] with i hi hb
  rw [hi]
  exact ⟨sqrt_nonneg _, sqrt_le_sqrt hb⟩

private lemma gain_side {k w v : ι → ℝ} {W : ℝ} (hk : Tendsto k l atTop)
    (hw : Tendsto (fun i => w i / log (k i)) l (𝓝 W))
    {M : ℝ} (h : ∀ᶠ i in (l : Filter ι), 0 ≤ w i - v i ∧ w i - v i ≤ M) :
    Tendsto (fun i => v i / log (k i)) l (𝓝 W) := by
  have m : Tendsto (fun i => M / log (k i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hk)
  have t := hw.sub m
  rw [sub_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t hw ?_ ?_
  · filter_upwards [h, hk.eventually (eventually_ge_atTop 1)] with i hi hk
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hi.2]) (log_nonneg hk)
  · filter_upwards [h, hk.eventually (eventually_ge_atTop 1)] with i hi hk
    exact div_le_div_of_nonneg_right (sub_nonneg.mp hi.1) (log_nonneg hk)

end Limits

universe u

theorem horizon : Horizon.{u} where
  shift l d N k w a s hk hw h := by
    obtain ⟨A,ha⟩ := snap_sqrt (f := a) hw (h.mono fun i h => h.size)
    obtain ⟨S,hs⟩ := snap (f := s) (ha.const_mul 2) (h.mono fun i h => ⟨h.nonneg,h.upper⟩)
    have tw : Tendsto (fun i => w i / log (k i)) l (𝓝 (A ^ 2)) :=
      (ha.pow 2).congr' (h.mono fun i h => h.side)
    have lo : √2 * A ≤ S + 0 :=
      le_of_tendsto_of_tendsto (ha.const_mul _) (hs.add ((tendsto_idealFrac d N).comp hk))
        (h.mono fun i h => h.lower)
    have a0 : 0 ≤ A := ge_of_tendsto ha <| h.mono fun i h => h.size.symm ▸ sqrt_nonneg _
    have sq := pow_le_pow_left₀ (by positivity) lo 2
    rw [mul_pow, sq_sqrt (by norm_num), add_zero] at sq
    exact ⟨_,_,ha,hs,sq,tw,fun _ => gain_side hk tw⟩
  cross l d N H J k w a e s hk hw h := by
    obtain ⟨A,ha⟩ := snap_sqrt (f := a) hw (h.mono fun i h => h.size)
    obtain ⟨S,hs⟩ := snap (f := s) (ha.const_mul (2 + H + J))
      (h.mono fun i h => ⟨h.nonneg,h.upper⟩)
    have hg := ((hs.add (Rect.tendsto_blur_zero ha
      ((tendsto_idealFrac d N).comp hk))).pow 2).sub
      ((ha.pow 2).const_mul (H ^ 2 + J ^ 2))
    rw [add_zero] at hg
    have key : ∀ᶠ i in (l : Filter _), e i ≤ (s i + Rect.blur (a i) (idealFrac d N (k i))) ^ 2 -
        (H ^ 2 + J ^ 2) * (a i) ^ 2 :=
      h.mono fun i h => le_sub_iff_add_le'.mpr (sqrt_le_iff.mp h.lower).2
    obtain ⟨E,he⟩ := snap (f := e) hg ((h.mono fun i h => h.gain).and key)
    exact ⟨_,_,_,ha,he,hs,le_of_tendsto_of_tendsto he hg key⟩

open Equiv Rect OAI.NumberTheory.Transcendence.Schanuel.Circuit

section Radius

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {M E S : Safe C.mood}

lemma input_radius (x xh xj : Hall C E) (b : Bool) :
    dist (hallO _ _) (input (hallO C M) x xh xj (hallO C S) b) ≤
      dist (hallO _ _) (cond b xh x) + dist (hallO _ _) (cond b x xj) := by
  rw [input, operand, Hall.hallO_pair]
  refine (dist_pack_le ..).trans ?_
  rw [Hall.hallO_pair, Hall.hallO_pair, Hall.hallO_pair,
    dist_pack_right, dist_pack_left, dist_pack_right]

end Radius

open scoped Alphabet

-- cf. CarryBounds.Clap/numbers normalization
private lemma normalize {a b e u d w : ℝ} (hu : 0 < u)
    (h : √(b * a ^ 2 + e * u ^ 2) ≤ d + blur a (w * u)) :
    √(b * (a/u)^2 + e) ≤ d/u + blur (a/u) w := by
  apply le_of_mul_le_mul_left _ hu
  have r (s : ℝ) : u * √s = √(u^2 * s) := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hu.le]
  rw [r, mul_add, mul_comm _ e, mul_left_comm _ b, ← mul_pow, mul_add,
    ← blur_mul hu.le, mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hu.ne', mul_comm u w]
  exact h

section

variable [OperatorBounds] [Digit] (F : ThermalInput) [Fact (FlagTests.FlagTemplateLaws F.C)] (hk : 1 < F.k)
    {I Y : Type} [Fintype I] [Alphabet Y]
    (n : ℕ) {K : Region} (e : Y ≃ (I → Word K)) (c : ℤ) (hot : Bool) {T : ℝ}

include hk in
lemma leg_normalized (hT : 0 < T) :
    (dist (anchor F _ hot T) (F.stepRead n (cutExt K e c) 0 T) / uSig F.k n T) ^ 2 =
      length I hot K c / log F.k := by
  have := F.unit_pos n
  have := log_pos hk
  rw [div_pow, leg_sq _ _ _ _ _ _ hT.le, ThermalInput.uSig_sq F hk.le]
  field_simp

include hk in
lemma leg_root (hT : 0 < T) :
    dist (anchor F _ hot T) (F.stepRead n (cutExt K e c) 0 T) / uSig F.k n T =
      √(length I hot K c / log F.k) := by
  rw [← leg_normalized F hk n e c hot hT, sqrt_sq (div_nonneg dist_nonneg
    (uSig_pos hk _ hT).le)]

lemma leg_scaled {t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) :
    dist (hallO _ _) (F.stepRead n (cutExt K e c) 0 (t * T)) =
      t * dist (hallO _ _) (F.stepRead n (cutExt K e c) 0 T) := by
  simpa only [zero_mul, one_mul, zero_sub, abs_neg, abs_of_nonneg ht, ThermalInput.stepRead_zero]
    using (F.stepRead_straight_high n (cutExt K e c) hT).dist_eq le_rfl ht

-- Also for RefrainProof. Upper proof formerly there; normalization here.
include hk in
lemma package {M S : Safe F.C.mood}
    (u : Bool → (ax M (F.page n Y) S ⇝ ax M (F.page n Y) S))
    (g : ∀ i, Perm (M i))
    (pt : ∀ b, run (gate (u b) g b) (hallO F.C _) = hallO _ _)
    {H J d v : ℝ} {N : ℕ} (hT : 0 < T) (hH : 2 ≤ H) (hJ : 2 ≤ J)
    (hv : 0 ≤ v) (hd : 0 ≤ d) :
    let x := F.stepRead n (cutExt K e c) 0
    let a := dist (hallO _ _) (x T)
    let U := uSig F.k n T
    let z b := output (u b) g (hallO _ _) (x T) (x (H*T)) (x (J*T)) (hallO _ _) b
    d ≤ dist (z false) (z true) →
    √((H ^ 2 + J ^ 2) * a ^ 2 + v * U ^ 2) ≤ d + blur a (idealErr (Nat.card I) N F.k n T) →
    Sightglass (Nat.card I) N H J F.k (length I false K c) (a/U) v (d/U) := by
  intro x a U z h k
  have hu : 0 < U := uSig_pos hk n hT
  refine ⟨leg_root F hk n e c false hT, div_nonneg hd hu.le, hv, ?_, normalize hu k⟩
  have rad (b : Bool) :
      dist (hallO _ _) (z b) ≤
        dist (hallO _ _) (cond b (x (H*T)) (x T)) +
          dist (hallO _ _) (cond b (x T) (x (J*T))) := by
    rw [← pt b]
    unfold z
    rw [output, dist_run]
    exact input_radius ..
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right (h.trans ((dist_triangle_left ..).trans
    ((add_le_add (rad false) (rad true)).trans ?_))) hu.le
  dsimp only [Bool.cond_false, Bool.cond_true, a, x]
  rw [leg_scaled _ _ _ _ hT.le ((by norm_num : (0:ℝ) ≤ 2).trans hJ),
    leg_scaled _ _ _ _ hT.le ((by norm_num : (0:ℝ) ≤ 2).trans hH)]
  apply le_of_eq; ring

end

theorem Scale.of_prerequisites [Ideals] : Scale where
  line hl hk _ _ _ n _ _ _ _ hp c _ hT := by
    dsimp only
    have : Fact _ := ⟨hl⟩
    have h := uSig_pos hk n hT
    exact
      { size := leg_root _ hk _ _ _ _ hT
        side := leg_normalized _ hk _ _ _ _ hT
        nonneg := div_nonneg (tangent_nonneg ..) h.le
        upper := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (tanShift_le hp ..) h.le
        lower := by
          rw [← mul_div_assoc, div_add' _ _ _ h.ne']
          exact div_le_div_of_nonneg_right
            (Ideals.lowerShift hl hk hp c le_rfl hT.le (fun _ => rfl)) h.le }
  cross := by
    intro _ I X Y A _ _ _ _ F hl hk K m e n S p q N hp hq c T H J hT hH hJ g
    dsimp only
    have := Fact.mk hl
    exact package F hk n e c (fun b => AdmissibleGate.perm (cond b q p))
      (rowMap (pageLen F.B n) g) (by intro; rw [gate_perm, permQ]) hT hH hJ
      (entropyGain_nonneg hk.le ..) (tangent_nonneg ..) (tangent_le ..)
      (Ideals.cross hl hk hp hq c hT.le hH hJ g)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.LimitStatistics
