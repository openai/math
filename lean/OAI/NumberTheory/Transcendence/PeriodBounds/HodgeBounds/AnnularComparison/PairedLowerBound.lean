module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.CoordinateHeights
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicLifts
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CarryBounds.Carry
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Square
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustnessProof

/-!
# Ideal lower bound, two copies

*Arithmetic estimates* H.7. Use MetricVelocity (single-copy shift and sector averaging).
Plus bounded carry ambiguity (CarryBounds.Dust) to bound movement
of the joint reading, so that the near square and quantitative
rectangle apply directly. Then pass to tangent.
Credits these developments and manuscripts. Compare `residue`'s
range argument to `reach` in CarryBounds.Shelf. Compare `effect_mv`
and `stamp_neg` in HodgeBounds.IdealAlignment.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open DigitWindows
open Real Equiv RetainedCoordinates LimitStatistics OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Rect Bins
open scoped Alphabet

section Carry

variable [Digit] {I X Y A : Type} [Fintype I] [DecidableEq I] {K : Region}
  (m : X ≃ Columns I K × A) (e : Y ≃ Columns I K) (c : ℤ)

def alsoSee (z : X × Y) :=
  (mainObs K m c z.1, (cutExt K e c z.2).2)

def effect (M : Matrix I I ℤ) : Matrix I (I ⊕ I) ℤ :=
  Matrix.of (fun i => Sum.elim (-M i) ((1 : Matrix I I ℤ) i))

lemma effect_mv (M : Matrix I I ℤ) (x y : Columns I K) :
    mv (effect M) (Sum.elim x y) = y - stamp K M x := by
  funext i
  simp only [mv_apply, Fintype.sum_sum_type]
  rw [Pi.sub_apply, sub_eq_add_neg, add_comm (y i)]
  congr 1
  · simp [effect]; rfl
  · simp [effect, Matrix.one_apply]

variable [Alphabet X] [Alphabet Y] [CyclicCoordinates.Claims]

omit [DecidableEq I] [CyclicCoordinates.Claims] in
public lemma fair_mainObs : Fair (mainObs K m c) := by
  have : Alphabet A := Alphabet.of_dvd (Y := X) (by
    rw [Nat.card_congr m, Nat.card_prod]; exact dvd_mul_left ..)
  exact fair_snd.comp ((fair_equiv (K.chop I c)).comp (fair_fst.comp (fair_equiv m)))

lemma residue (p : Perm (X × Y)) (N : ℕ) (hp : Ready K m e p N) :
    ∃ δ : X × Y → Columns I (K.high c),
      Refines (fun z => (alsoSee m e c z, δ z)) (alsoSee m e c ∘ p) ∧
      shannon δ ≤ margin (Nat.card I) N := by
  obtain ⟨M,hM,hn,hb,hs⟩ := hp
  let B := effect M
  let v (z : X × Y) := Sum.elim (m z.1).1 (e z.2)
  let w (q : Columns I (K.high c) × Columns I (K.high c)) := Sum.elim q.1 q.2
  let δ z := (alsoSee m e c (p z)).2 - mv B (w (alsoSee m e c z))
  refine ⟨δ, ?_, ?_⟩
  · intro x y h
    obtain ⟨h,k⟩ := Prod.mk.inj h
    apply Prod.ext
    · change mainObs _ _ _ (p x).1 = mainObs _ _ _ (p y).1
      rw [(hs x.1 x.2).1, (hs y.1 y.2).1]
      exact congrArg Prod.fst h
    · unfold δ at k
      rw [h, sub_left_inj] at k
      exact k
  · have hd : (Set.range δ).ncard ≤ (2 * Fintype.card (I ⊕ I) * N + 1) ^ Nat.card I := by
      refine (Set.ncard_le_ncard ?_ (Set.finite_range _)).trans (K.chop_dust c B ?_)
      · rintro _ ⟨z,rfl⟩
        refine ⟨v z, ?_⟩
        dsimp only [δ]
        have : mv B (v z) = e (p z).2 :=
          (effect_mv ..).trans (hs z.1 z.2).2.symm
        have t : (K.chop _ c (v z)).2 = w (alsoSee m e c z) := by ext j; cases j <;> rfl
        rw [this, t]; rfl
      · rintro i (j|j)
        · simpa [B, effect] using (Int.ofNat_le.mpr (hb i j))
        · simp only [B, effect, Matrix.of_apply, Sum.elim_inr, Matrix.one_apply]
          split <;> simp only [abs_one, abs_zero] <;> omega
    refine (shannon_le_range δ).trans ((log_le_log
      (Nat.cast_pos.mpr ((Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _)))
      (Nat.cast_le.mpr hd)).trans ?_)
    rw [Nat.cast_pow, log_pow, Fintype.card_sum, ← Nat.card_eq_fintype_card]
    unfold margin
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    apply (log_le_sub_one_of_pos (by positivity)).trans
    linarith

end Carry

section

variable [Digit] [OperatorBounds] [NegligiblePermutation] (F : ThermalInput) [Fact (FlagTests.FlagTemplateLaws F.C)]
  (hk : 1 < F.k) (n : ℕ) {X Y Z : Type} [Alphabet X]

include hk

lemma move_read (d N : ℕ) (p : Perm X)
    (f : X → Y) (δ : X → Z)
    (h : Refines (fun x => (f x, δ x)) (f ∘ p)) (hs : shannon δ ≤ margin d N)
    {v : ℝ} (hv : 0 ≤ v) :
    dist (F.flashStat n f 0 v) (run ((F.sites n).embed p) (F.flashStat n f 0 v))
      ≤ idealErr d N F.k n v := by
  refine le_of_sq_le_sq ((F.flashSkein.dist_run_read_sq_le (F.sites n) p f δ h
    (F.k_mul_nonneg le_rfl) (F.k_mono hv)).trans ?_) (idealErr_nonneg hk hv ..)
  rw [err_convert F hk, ThermalInput.sites_v, mul_zero, sub_zero]
  calc
    _ = 4 * ((F.unit n * v) ^ 2 * shannon δ) := by rw [mul_pow, mul_pow (F.unit n), F.unit_sq]; ring
    _ ≤ _ := by
      rw [mul_pow 4, mul_pow (F.unit n * v), sq_sqrt (margin_nonneg ..)]
      have hδ := shannon_nonneg δ
      gcongr
      norm_num

lemma gain_perm [Alphabet Y] {f : X → Y} (hf : Fair f) (g : Perm X)
    {v : ℝ} (hv : 0 ≤ v) :
    entropyGain F.k f g * uSig F.k n v ^ 2 ≤
      dist (F.flashStat n f 0 v) (run ((F.sites n).embed g) (F.flashStat n f 0 v)) ^ 2 := by
  refine le_trans (le_of_eq ?_) (perm_entropy F n hf g hv)
  have := log_pos hk
  rw [F.uSig_sq hk.le, entropyGain]
  field_simp

omit hk in
lemma read_radius_sq [Alphabet Y] {f : X → Y} (hf : Fair f) {v : ℝ} (hv : 0 ≤ v) :
    dist (hallO _ _) (F.flashStat n f 0 v) ^ 2 = (F.unit n * v) ^ 2 * width Y := by
  rw [← F.flashStat_zero n f, F.flashStat_sq_long n (Refines.refl _) le_rfl le_rfl le_rfl hv,
    hf.shannon]
  ring

end

section Endpoint

variable [Heats] [NegligiblePermutation] [CyclicCoordinates.Claims]

variable [Digit] {I X Y A : Type} [Fintype I] [DecidableEq I]
    [Alphabet X] [Alphabet Y] {F : ThermalInput} [Fact (FlagTests.FlagTemplateLaws F.C)] (hk : 1 < F.k)
    {K : Region} {m : X ≃ Columns I K × A} {e : Y ≃ Columns I K}
    {n : ℕ} {S : Safe F.C.mood}
    {p q : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {N : ℕ}
    (hp : Paint F n S p (fun σ => Ready K m e σ N))
    (hq : Paint F n S q (fun σ => Ready K m e σ N))
    (c : ℤ) {v H J : ℝ} (hv : 0 ≤ v) (hH : 2 ≤ H) (hJ : 2 ≤ J)
    (g : Perm X)

include hk hv hp

lemma move :
    shift (AdmissibleGate.perm p) (F.flashStat n (mainObs K m c) 0 v)
      (F.stepRead n (cutExt K e c) 0 v) (hallO _ _) ≤ idealErr (Nat.card I) N F.k n v := by
  refine shift_le F n hp ?_
  intro σ h
  obtain ⟨δ,hδ,hs⟩ := residue m e c σ N h
  unfold drift
  rw [F.stepRead_flash _ _ le_rfl hv, ← F.flashStat_pair _ _ _ le_rfl hv]
  exact move_read F hk n _ _ σ (alsoSee m e c) δ hδ hs hv

lemma sq_ready :
    square (hallO _ _) (F.flashStat n (mainObs K m c) 0 v)
      (hallO _ _) (F.stepRead n (cutExt K e c) 0 v) (hallO _ _)
      (run (AdmissibleGate.perm p) (operand (hallO _ _) (F.stepRead n (cutExt K e c) 0 v) (hallO _ _)))
      (idealErr (Nat.card I) N F.k n v) := by
  have he := idealErr_nonneg hk hv (Nat.card I) N n
  refine metric_square _ he ?_ ?_ (move hk hp c hv) ?_
  · apply le_add_of_le_of_nonneg _ he
    apply le_of_sq_le_sq _ dist_nonneg
    rw [read_radius_sq F n (fair_mainObs m c) hv]
    exact (leg_sq F n K e c false hv).ge
  · rw [shift, operand, ← Hall.hallO_pair, ← Hall.hallO_pair, permQ, dist_self]
    exact he
  · exact shift_made hk (hp.mono fun _ => Ready.made) c le_rfl hv (fun _ => rfl)

include hq hH hJ

lemma endpoint :
    let x (t : ℝ) := F.stepRead n (cutExt K e c) 0 t
    let a := dist (hallO _ _) (x v)
    let z := fun r => output (AdmissibleGate.perm r) (rowMap (pageLen F.B n) g)
      (hallO _ _) (x v) (x (H*v)) (x (J*v)) (hallO F.C S)
    √((H ^ 2 + J ^ 2) * a ^ 2 + entropyGain F.k (mainObs K m c) g * uSig F.k n v ^ 2)
      ≤ dist (z p false) (z q true) + blur a (idealErr (Nat.card I) N F.k n v) := by
  have step := square.outputs (F.stepRead_straight_high n (cutExt K e c) hv)
    (bm := hallO _ _) (s := hallO _ _) (y := F.flashStat n (mainObs K m c) 0 v)
    (ε := idealErr (Nat.card I) N F.k n v) (AdmissibleGate.perm p) (AdmissibleGate.perm q)
    (rowMap (pageLen F.B n) g) (H := H) (J := J)
  simp only [zero_mul, one_mul, ThermalInput.stepRead_zero] at step
  refine le_trans (sqrt_le_sqrt (add_le_add le_rfl
    (gain_perm F hk n (fair_mainObs m c) g hv))) ?_
  exact (step (sq_ready hk hp c hv) (sq_ready hk hq c hv) hH hJ).lower

end Endpoint

/-! ## Going to tangent -/

lemma shortQ_output [OperatorBounds] {ι : Type} {C : PriceSystem ι} {M E S : Safe C.mood}
    (p : ∀ i, Perm (ax M E S i)) (g : ∀ i, Perm (M i))
    (x : ℝ → Hall C E) (ht : ∀ r : ℝ, 0 ≤ r → ∀ t, shortQ (x r) t = x (t * r))
    {H J v : ℝ} (hH : 2 ≤ H) (hJ : 2 ≤ J) (hv : 0 ≤ v) (b : Bool) :
    let z s := output (AdmissibleGate.perm p) g (hallO _ _) (x s) (x (H*s)) (x (J*s)) (hallO _ _) b
    ∀ t, shortQ (z v) t = z (t * v) := by
  dsimp only; intro t
  rw [output, output, gate_perm, shortQ_run]
  have hj : 0 ≤ J*v := mul_nonneg (by linarith) hv
  have hh : 0 ≤ H*v := mul_nonneg (by linarith) hv
  rw [mul_left_comm H (t:ℝ), mul_left_comm J (t:ℝ)]
  cases b <;>
    simp only [input, operand, Bool.cond_false, Bool.cond_true, shortQ_pack, shortQ_zero, ht _ hv,
      ht _ hj, ht _ hh]

open Filter _root_.Topology

private lemma aim [OperatorBounds] {ι : Type} {C : PriceSystem ι} {M : Safe C.mood}
    {v b e : ℝ} (hv : 0 ≤ v)
    (a u r : ℝ → ℝ)
    (ha : ∀ t : ℝ, 0 ≤ t → a (t*v) = t * a v)
    (hu : ∀ t, u (t*v) = t * u v) (hr : ∀ t, r (t*v) = t * r v)
    (x y : ℝ → Hall C M) (hx : ∀ t, shortQ (x v) t = x (t*v))
    (hy : ∀ t, shortQ (y v) t = y (t*v))
    (h : ∀ s, 0 ≤ s →
      √(b * a s ^ 2 + e * u s ^ 2) ≤ dist (x s) (y s) + blur (a s) (r s)) :
    √(b * a v ^ 2 + e * u v ^ 2) ≤
      tangent (hallO _ _) (x v) (y v) + blur (a v) (r v) := by
  have := time_neBot
  refine ge_of_tendsto ((limit_tangent ..).add_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < (t:ℝ) at ht
  specialize h _ (mul_nonneg ht.le hv)
  rw [ha _ ht.le, hu, hr, blur_mul ht.le, ← hx, ← hy] at h
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul, div_mul_cancel₀ _ ht.ne', mul_comm _ (t:ℝ), ← rsqrt_mul ht.le,
    mul_comm _ (t:ℝ)]
  refine le_trans (le_of_eq ?_) h
  congr 1
  ring

public theorem Ideals.of_prerequisites [Heats] [NegligiblePermutation] [CyclicCoordinates.Claims] : Ideals where
  lowerShift hl hk _ _ _ _ _ _ _ _ hp c _ _ hu hv hz :=
    have := Fact.mk hl
    tanShift_made hk hp c hu hv hz
  cross := by
    intro _ I X Y A _ _ _ _ F hl hk K m e n S p q N hp hq c v H J hv hH hJ g
    have := Fact.mk hl
    let x s := F.stepRead n (cutExt K e c) 0 s
    have hx r (hr : 0 ≤ r) (t : unitInterval) : shortQ (x r) t = x (t*r) := by
      simpa only [shortQ, x, mul_zero] using F.stepRead_shorten n (cutExt K e c) le_rfl hr t
    let G := rowMap (pageLen F.B n) g
    let z r b s := output (AdmissibleGate.perm r) G (hallO F.C (F.page n X)) (x s)
      (x (H*s)) (x (J*s)) (hallO F.C S) b
    exact aim (b := H^2 + J^2) (e := entropyGain F.k (mainObs K m c) g)
      hv (fun s => dist (hallO _ _) (x s)) (uSig F.k n)
      (idealErr (Nat.card I) N F.k n)
      (fun _ ht => leg_scaled F n e c hv ht)
      (fun _ => mul_assoc ..)
      (fun _ => idealErr_mul ..)
      (z p false) (z q true)
      (shortQ_output p G x hx hH hJ hv false)
      (shortQ_output q G x hx hH hJ hv true)
      (fun _ hs => endpoint hk hp hq c hs hH hJ g)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
