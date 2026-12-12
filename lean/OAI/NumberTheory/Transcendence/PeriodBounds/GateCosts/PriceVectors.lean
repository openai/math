module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.GateCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.RadiusBounds
import OAI.NumberTheory.Transcendence.Shared.TaylorShift

/-!
# Fast quotes

Rewrite thermal-bit prices in power-law form and deduce:

* continuity bound for a ghost gate controlled on the site label,
* uniform bound for tiny holomorphic perturbations on a list of bit blocks.

See PeriodRelations Fleck and Meromorphic.Tail; extensively adapted.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL Shear Pin
open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

variable {F : ThermalInput} {n : ℕ} {X : Safe F.b.arch}
  {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
  {S : Safe F.b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)]

local notation "Λ" => Lane F n X

abbrev withBit (ghost : S (F.page n Q)) (hot : S (F.page n Bit)) :=
  run (F.zipG n Q Bit) (ghost ⊠ hot)

structure GatePriceControl (x : S X) (ghost : S (F.page n Q)) (hot : S (F.page n Bit))
    (C r : ℝ) : Prop where
  C0 : 0 ≤ C
  r0 : 0 < r
  free : ∀ g : Spot F n → ComplexGL (Q × Bit), (∀ i, Uni (g i)) →
    Paid x (withBit ghost hot) (fun z => g (spot z)) 0
  bit {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) {f : Λ → ℂ} (hf : ∀ z, ‖f z‖ ≤ d)
    {i j} (h : i ≠ j) :
    Paid x hot (fun z => additive h (f z)) (C * d ^ r)

variable [IsometricGates S] {x : S X} {ghost : S (F.page n Q)} {hot : S (F.page n Bit)}

namespace Paid

lemma unit {g : Λ → ComplexGL Q} (h : ∀ z, g z = 1) : Paid x ghost g 0 :=
  from_eq ((mint x ghost).one : Paid x ghost 1 0) h le_rfl

lemma adj {u g : Λ → ComplexGL Q} {p : ℝ}
    (hu : Paid x ghost u 0) (hg : Paid x ghost g p) :
    Paid x ghost (fun z => (u z)⁻¹ * g z * u z) p :=
  (mint x ghost).of_eq ((mint x ghost).mul ((mint x ghost).mul ((mint x ghost).inv hu) hg) hu)
    rfl (by simp)

omit [IsometricGates S] in
lemma limit {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → ℝ} {q : ℝ} {g : Λ → ComplexGL Q}
    (h : Tendsto p l (𝓝 q)) (ev : ∀ᶠ i in l, Paid x ghost g (p i)) :
    Paid x ghost g q :=
  let ⟨_,w⟩ := ev.exists
  ⟨w.floats, ge_of_tendsto (h.mul_const _) (ev.mono fun _ a => a.le)⟩

end Paid

namespace GatePriceControl

variable {C r : ℝ} (T : GatePriceControl x ghost hot C r)

include T

lemma base {u : ComplexGL Q} (h : Uni u) : Paid x ghost (fun _ => u) 0 :=
  Paid.drop (z := hot) (float_mail_const u) (T.free (fun _ => u.kronecker 1) fun _ => h.kronecker .one)

lemma shear {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) {f : Λ → ℂ} (hf : ∀ z, ‖f z‖ ≤ d)
    {i j} (h : i ≠ j) :
    Paid x ghost (fun z => additive h (f z)) (2*(C*d^r)) :=
  pair_pay (hot := hot) (fun g hu => T.free (fun _ => g) fun _ => hu) zero_lt_one (fun z => (hf z).trans hd')
    (T.bit hd hd' (fun z => by rw [norm_div,Complex.norm_ofNat]; linarith [hf z]) _) h

lemma build {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    {Y : Λ → Matrix Q Q ℂ} {L : List (Needle Q)}
    (small : ∀ N ∈ L, ∀ z, ‖N.coeff (Y z)‖ ≤ d) :
    Paid x ghost (fun z => string L (Y z)) (L.length * (2*(C*d^r))) := by
  induction L with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul]
    exact Paid.unit fun _ => rfl
  | cons N L ih =>
    obtain ⟨hs,hl⟩ := List.forall_mem_cons.mp small
    have p := Paid.adj (T.base N.uni) (T.shear hd hd' hs N.ne)
    exact (p.prod (ih hl)).from_eq (fun _ => rfl)
      (by rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm])

omit T in
def range (P : Chart Q) := min P.r (1/P.A)

omit T [Nonempty Q] in
lemma range_pos (P : Chart Q) : 0 < range P :=
  lt_min P.pos (one_div_pos.mpr (zero_lt_one.trans_le P.A_one))

omit T [Nonempty Q] in
lemma near {P : Chart Q} {d : ℝ} (h : d ≤ range P) : d ≤ P.r ∧ P.A * d ≤ 1 :=
  ⟨h.trans (min_le_left ..), (le_div_iff₀' (zero_lt_one.trans_le P.A_one)).mp
    (h.trans (min_le_right ..))⟩

lemma split (P : Chart Q) {d : ℝ} (hd : 0 ≤ d) (h : d ≤ range P)
    {g : Λ → ComplexGL Q} (hg : ∀ z, ‖(g z).val - 1‖ ≤ d) {p : ℝ}
    (center : Paid x ghost (fun z => wave fun _ => P.trace (g z).val) p) :
    Paid x ghost g (p + P.list.length * (2*(C*(P.A*d)^r))) := by
  have a := zero_le_one.trans P.A_one
  have b := near h
  have u := T.build (mul_nonneg a hd) b.2 (L := P.list) (Y := fun z => (g z).val)
    fun N n z => (P.small N n _ ((hg z).trans b.1)).2.trans
      (mul_le_mul_of_nonneg_left (hg z) a)
  exact (center.prod u).from_eq (fun z => P.factor _ ((hg z).trans b.1)) le_rfl

lemma float_sl (P : Chart Q) {g : Λ → ComplexGL Q} (hg : ∀ z, ‖(g z).val - 1‖ ≤ range P)
    (det : ∀ z, (g z).val.det = 1) :
    BoundedSurj (mail g) :=
  (T.split P (range_pos _).le le_rfl hg (Paid.unit fun z => by
    rw [P.sl _ ((hg z).trans (min_le_left ..)) (det z)]
    exact wave_zero)).floats

def coeff (P : Chart Q) (C r : ℝ) :=
  2 * P.A + P.list.length * (2*(C*P.A^r))

lemma holder (r1 : r ≤ 1) (P : Chart Q) {d : ℝ} (hd : 0 ≤ d) (h : d ≤ range P)
    {I : Type} (m : Λ → I)
    (labels : ∀ (f : I → ℂ) (t : ℝ), 0 ≤ t → (∀ i, ‖f i‖ ≤ t) →
      Paid x ghost (fun z => wave (fun _ => f (m z))) (2*t))
    {g : I → ComplexGL Q} (hg : ∀ i, ‖(g i).val - 1‖ ≤ d) :
    Paid x ghost (fun z => g (m z)) (coeff P C r * d^r) := by
  have a := zero_le_one.trans P.A_one
  have b := near h
  refine (T.split P hd h (fun z => hg (m z))
    (labels (fun i => P.trace (g i).val) (P.A*d) (by positivity)
      fun i => (P.trace_small _ ((hg i).trans b.1)).2.trans
        (mul_le_mul_of_nonneg_left (hg i) a))).enlarge ?_
  have d1 : d ≤ 1 := (le_mul_of_one_le_left hd P.A_one).trans b.2
  rw [Real.mul_rpow a hd, coeff,add_mul, ← mul_assoc 2 P.A]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one hd d1 r1) (by positivity))
    (by apply le_of_eq;ring)

/-- Price vector of coefficients across blocks. -/
def Sheet (_ : GatePriceControl x ghost hot C r) {i j : Bit} (h : i ≠ j)
    (f : Λ → Q → ℂ) (p : ℝ) :=
  Paid x (withBit ghost hot) (fun z => block (fun q => additive h (f z q))) p

section blocks

variable {i j : Bit} (h : i ≠ j)

lemma zero : T.Sheet h 0 0 :=
  Paid.unit fun z => by simp only [Pi.zero_apply,additive_zero]; exact map_one _

lemma plus {f g : Λ → Q → ℂ} {p q : ℝ} (a : T.Sheet h f p) (b : T.Sheet h g q) :
    T.Sheet h (f + g) (p+q) :=
  (Paid.prod a b).from_eq (fun z => by simp [additive_add, ← map_mul, Pi.mul_def]) le_rfl

lemma sum {J : Type} (f : J → Λ → Q → ℂ) (p : J → ℝ) (S : Finset J)
    (a : ∀ k, T.Sheet h (f k) (p k)) :
    T.Sheet h (∑ k ∈ S, f k) (∑ k ∈ S, p k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using T.zero h
  | insert k S ne ih =>
    rw [Finset.sum_insert ne, Finset.sum_insert ne]
    exact T.plus h (a k) ih

lemma line (w : Spot F n → Q → ℂ) (hw : ∀ t q, ‖w t q‖ ≤ 2)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) {f : Λ → ℂ} (hf : ∀ z, ‖f z‖ ≤ d) :
    T.Sheet h (fun z q => w (spot z) q * f z) (2*(C*d^r)) :=
  (Paid.mint x _).block_wave spot T.free h ((T.bit hd hd' hf h).prepend ghost) w hw

lemma area {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) {f : Λ → Q → ℂ}
    (hf : ∀ z q, ‖f z q‖ ≤ d) :
    T.Sheet h f (Fintype.card Q * (2*(C*d^r))) := by
  have w := T.sum h _ (fun _ => 2*(C*d^r)) Finset.univ fun q' : Q =>
    T.line h (fun _ q => if q = q' then 1 else 0) (by intros; split <;> norm_num)
      hd hd' (fun z => hf z q')
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at w
  convert! w using 1
  funext z q
  simp [Finset.sum_apply,ite_mul]

lemma series {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    {f : Λ → Q → ℂ} (g : ℕ → Λ → Q → ℂ)
    (hg : ∀ m z q, ‖g m z q‖ ≤ d ^ m)
    (hf : ∀ z q, HasSum (fun m => g m z q) (f z q)) {p : ℕ → ℝ} {a : ℝ}
    (hp : HasSum p a) (pay : ∀ m, T.Sheet h (g m) (p m)) :
    T.Sheet h f a := by
  let e m := d ^ m / (1 - d)
  have pos := sub_pos.mpr hd'
  have t : Tendsto e atTop (𝓝 0) :=
    by simpa using ((hasSum_geometric_of_lt_one hd hd').summable.tendsto_atTop_zero).div_const (1-d)
  have k := hp.tendsto_sum_nat.add
    ((((t.rpow_const (.inr T.r0.le)).const_mul C).const_mul 2).const_mul (Fintype.card Q : ℝ))
  simp only [Real.zero_rpow T.r0.ne',mul_zero,add_zero] at k
  apply Paid.limit k
  filter_upwards [t.eventually (ge_mem_nhds zero_lt_one)] with m hm
  have err (z q) : ‖(f - ∑ i ∈ Finset.range m, g i) z q‖ ≤ e m := by
    simp only [Pi.sub_apply,Finset.sum_apply]
    rw [norm_sub_rev]
    simpa [e] using norm_sub_le_of_geometric_bound_of_hasSum hd'
      (fun i => (hg i z q).trans_eq (one_mul _).symm) (hf z q) m
  have w := T.plus h (T.sum h g p (Finset.range m) pay) (T.area h (by unfold e; positivity) hm err)
  rw [add_sub_cancel] at w
  exact w

abbrev D := closedBall (0 : ℂ) 1

def rate (C r d : ℝ) := 2*C*d^r/(1-d^r)

lemma pitch {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (f : Spot F n → Q → ℂ → ℂ)
    (hol : ∀ t q, DiffContOnCl ℂ (f t q) (ball 0 1))
    (null : ∀ t q, f t q 0 = 0)
    (small : ∀ t q z, z ∈ D → ‖f t q z‖ ≤ 1)
    {y : Λ → ℂ} (hy : ∀ z, ‖y z‖ ≤ d) :
    T.Sheet h (fun z q => f (spot z) q (y z)) (rate C r d) := by
  have b (t q k) : ‖tcoeff (f t q) 0 k‖ ≤ 1 := by
    simpa using norm_tcoeff_le zero_lt_one (hol t q)
      (fun z hz => small t q z (sphere_subset_closedBall hz)) k
  have s := hasSum_geometric_of_lt_one (Real.rpow_nonneg hd r) (Real.rpow_lt_one hd hd' T.r0)
  rw [rate,div_eq_mul_inv]
  apply T.series h hd hd' (fun k z q => tcoeff (f (spot z) q) 0 (k+1) * y z ^ (k+1))
    _ _ (s.mul_left _)
  · intro k
    rw [show 2*C*d^r*(d^r)^k = 2*(C*(d^(k+1))^r) by rw [← Real.rpow_pow_comm hd,pow_succ];ring]
    apply T.line h _ (fun t q => (b t q _).trans (by norm_num)) (by positivity)
      (pow_le_one₀ hd hd'.le)
    intro z;rw [norm_pow];gcongr; exact hy z
  · intro k z q
    rw [norm_mul,norm_pow]
    calc
      _ ≤ 1*d^(k+1) := by gcongr; exact b ..; exact hy z
      _ ≤ _ := by rw [one_mul,pow_succ]; exact mul_le_of_le_one_right (by positivity) hd'.le
  · intro z q
    apply (hasSum_nat_add_iff (f := fun m => tcoeff (f (spot z) q) 0 m * y z ^ m) 1).mpr
    have yz : y z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ((hy z).trans_lt hd')
    simpa [tcoeff,mul_comm,null] using hasSum_tcoeff_shift (hol (spot z) q).1 yz 0

end blocks

lemma spin {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1) (N : Needle Bit)
    (g : Spot F n → Q → ℂ → Matrix Bit Bit ℂ)
    (hol : ∀ t q, AnalyticOnNhd ℂ (fun z => N.coeff (g t q z)) D)
    (null : ∀ t q, N.coeff (g t q 0) = 0)
    (small : ∀ t q z, z ∈ D → ‖N.coeff (g t q z)‖ ≤ 1)
    {y : Λ → ℂ} (hy : ∀ z, ‖y z‖ ≤ d) :
    Paid x (withBit ghost hot) (fun z => block (fun q => turn N (g (spot z) q (y z)))) (rate C r d) := by
  have p := T.pitch N.ne hd hd' (fun t q z => N.coeff (g t q z))
    (fun t q => (hol t q).differentiableOn.diffContOnCl_ball (Set.Subset.refl D)) null small hy
  refine (Paid.adj (T.free (fun _ => block (fun _ => N.base)) fun _ => .block fun _ => N.uni) p).from_eq
    (fun z => ?_) le_rfl
  rw [← map_inv, ← map_mul, ← map_mul]
  rfl

lemma band (P : Chart Bit) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (g : Spot F n → Q → ℂ → ComplexGL Bit)
    (hol : ∀ t q, AnalyticOnNhd ℂ (fun z => (g t q z).val) D)
    (null : ∀ t q, g t q 0 = 1)
    (small : ∀ t q z, z ∈ D → ‖(g t q z).val - 1‖ ≤ range P)
    (det : ∀ t q z, z ∈ D → (g t q z).val.det = 1)
    {y : Λ → ℂ} (hy : ∀ z, ‖y z‖ ≤ d) :
    Paid x (withBit ghost hot) (fun z => block (fun q => g (spot z) q (y z)))
      (P.list.length * rate C r d) := by
  suffices ∀ (L : List (Needle Bit)), (∀ N ∈ L, Small P.r P.A N.coeff) →
      Paid x (withBit ghost hot) (fun z => block (fun q => string L (g (spot z) q (y z)).val))
        (L.length * rate C r d) by
    refine (this P.list P.small).from_eq (fun z => congrArg block (funext fun q => ?_)) le_rfl
    have m := mem_closedBall_zero_iff.mpr ((hy z).trans hd'.le)
    have h := (near (small (spot z) q _ m)).1
    exact (P.factor _ h).trans (by
      rw [P.sl _ h (det _ _ _ m), show wave (fun _ : Bit => 0) = _ from wave_zero, one_mul])
  intro L
  induction L with
  | nil =>
    intro
    rw [List.length_nil,Nat.cast_zero,zero_mul]
    exact Paid.unit fun _ => map_one block
  | cons N L ih =>
    intro h
    obtain ⟨hN,hL⟩ := List.forall_mem_cons.mp h
    have hz : N.coeff 1 = 0 := by
      simpa using (hN 1 (by simpa using P.pos.le)).2
    have p := T.spin hd hd' N (fun t q z => (g t q z).val)
      (fun t q z m => (hN _ (near (small t q z m)).1).1.comp
        (f := fun v => (g t q v).val) (hol t q z m))
      (by simp [null,hz])
      (fun t q z m => let a := near (small t q z m); (hN _ a.1).2.trans a.2)
      hy
    refine (p.prod (ih hL)).from_eq (fun z => ?_)
      (by rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm])
    rw [Pi.mul_apply, ← map_mul]
    rfl

omit T [Nonempty Q] in
lemma wave_small {w : Q → ℂ} (P : Chart Q) (h : ∀ i, ‖w i‖ ≤ range P/2) :
    ‖(wave w).val - 1‖ ≤ range P := by
  rw [wave_val, ← Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (range_pos P).le).mpr
  intro i
  have hi := h i
  have a := near (le_refl (range P))
  have b := le_mul_of_one_le_left (range_pos P).le P.A_one
  exact (Complex.norm_exp_sub_one_le (by linarith : ‖w i‖ ≤ 1)).trans (by linarith)

omit T [Nonempty Q] in
lemma wave_power (w : Q → ℂ) (n : ℕ) :
    wave (fun q => n * w q) = wave w ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul,pow_zero]; exact wave_zero
  | succ n ih => rw [pow_succ,← ih, ← wave_add]; simp [add_mul,Pi.add_def]

lemma wave_float {w : Λ → Q → ℂ} (bal : ∀ z, ∑ i, w z i = 0)
    {B : ℝ} (h : ∀ z i, ‖w z i‖ ≤ B) :
    BoundedSurj (mail fun z => wave (w z)) := by
  obtain ⟨P⟩ := exists_chart (Q := Q)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (B / (range P/2)))
  have np := (max_lt_iff.mp hn).1
  have nb := (div_lt_iff₀ (half_pos (range_pos P))).mp (max_lt_iff.mp hn).2
  let g z := wave (fun i => w z i / n)
  have e : (fun z => wave (w z)) = g ^ n := by
    have n' : (n : ℂ) ≠ 0 := by exact_mod_cast np.ne'
    funext z
    rw [Pi.pow_apply]
    simp [g,← wave_power,mul_div_cancel₀ _ n']
  have s (z) : ‖(g z).val - 1‖ ≤ range P := by
    apply wave_small
    intro
    rw [norm_div,Complex.norm_natCast, div_le_iff₀' np]
    exact (h _ _).trans nb.le
  have d (z) : (g z).val.det = 1 := by
    simp [g,Matrix.det_diagonal, ← Complex.exp_sum,← Finset.sum_div,bal]
  rw [e,map_pow]
  have p := T.float_sl P s d
  generalize n = m
  induction m with
  | zero => rw [pow_zero]; exact .one
  | succ m ih => rw [pow_succ]; exact ih.mul p

omit T in
def turnPair {Q : Type} (e : Equiv.Perm Q) : Equiv.Perm (Q × Bit) :=
  (Equiv.prodComm ..).trans ((Equiv.prodShear (.refl _) (fun i => if i = 0 then .refl _ else e)).trans
    (Equiv.prodComm ..))

lemma frequencies (P : Chart Bit) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1)
    (w : Spot F n → Q → ℂ) (hw : ∀ t q, ‖w t q‖ ≤ range P/2)
    (sym : ∀ t, ∃ e : Equiv.Perm Q, ∀ q, w t (e q) = - w t q)
    {y : Λ → ℂ} (hy : ∀ z, ‖y z‖ ≤ d) :
    Paid x ghost (fun z => wave (fun q => y z * w (spot z) q)) (P.list.length * rate C r d) := by
  choose e he using sym
  let W t q a (i : Bit) := a * w t (turnPair (e t) (q,i)).1
  let g t q a := wave (W t q a)
  have gHol t q : AnalyticOnNhd ℂ (fun a => (g t q a).val) D := by
    have k : Differentiable ℂ (fun a => (g t q a).val) := by
      simp_rw [g,wave_val]
      let l := (Matrix.diagonalLinearMap Bit ℂ ℂ).toContinuousLinearMap
      change Differentiable ℂ (fun a => l (fun i => Complex.exp (a * _)))
      fun_prop
    exact fun _ _ => k.analyticAt _
  have gDet (t q a) (_ : a ∈ D) : (g t q a).val.det = 1 := by
    simp [g, W, Matrix.det_diagonal, Fin.prod_univ_two,turnPair,he,← Complex.exp_add]
  have mag (a : ℂ) (ha : ‖a‖ ≤ 1) (t q) : ‖a * w t q‖ ≤ range P/2 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hw _ _)
  have p := T.band P hd hd' g gHol
    (by intros; simp only [g,W,zero_mul]; exact wave_zero)
    (fun _ _ _ ha => wave_small P (fun _ => mag _ (mem_closedBall_zero_iff.mp ha) _ _))
    gDet hy
  have b := Paid.adj (T.free (fun t => (perm (turnPair (e t)))⁻¹) (fun _ => .inv (.perm _))) p
  have zer (t) : ∑ q, w t q = 0 := by
    have h := Equiv.sum_comp (e t) (w t)
    simp_rw [he,Finset.sum_neg_distrib] at h
    exact neg_eq_self.mp h
  apply Paid.drop (z := hot) (T.wave_float (fun z => by rw [← Finset.mul_sum,zer,mul_zero])
    (fun z q => mag _ ((hy z).trans hd'.le) _ _))
  refine b.from_eq (fun z => ?_) le_rfl
  rw [inv_inv, perm_conj, ← wave_zero, wave_kron]
  simp only [g,W,ComplexGL.block_wave,wire_wave]
  apply congrArg wave
  funext
  simp [Function.uncurry]

omit T in
def surcharge (C s b : ℝ) := 2*C/(1-Real.exp (-s*b))

omit T in
lemma rate_exp {k s a b : ℝ} (hc : 0 ≤ C) (hk : 0 < k)
    (hs : 0 < s) (hb : 0 < b) (h : b ≤ a) :
    rate C (s/k) (Real.exp (-a*k)) ≤ surcharge C s b * Real.exp (-s*a) := by
  rw [rate, ← Real.exp_mul,show -a*k*(s/k) = -s*a by field_simp,
    surcharge,div_mul_eq_mul_div]
  have p : Real.exp (-s*b) < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul]; simp; positivity)
  apply div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr p)
  rw [sub_le_sub_iff_left, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hs.le)

def flood (P : Chart Bit) (B b : ℝ) : ℕ :=
  ⌊(2/b*B)/(range P/2)⌋₊ + 1

def ticket (P : Chart Bit) (C s B b : ℝ) :=
  (flood P B b : ℝ) * P.list.length * surcharge C s (b/2)

omit T in
lemma phase {s : ℝ} (T' : GatePriceControl x ghost hot C (s/F.k)) (P : Chart Bit) {B a b : ℝ}
    (hb : 0 < b) (ha : b ≤ a)
    (w : Spot F n → Q → ℂ) (hw : ∀ t q, ‖w t q‖ ≤ B)
    (sym : ∀ t, ∃ e : Equiv.Perm Q, ∀ q, w t (e q) = - w t q)
    {z : Λ → ℂ} (hz : ∀ i, ‖z i‖ ≤ Real.exp (-a*F.k)) :
    Paid x ghost (fun i => wave (fun q => F.k * (z i * w (spot i) q)))
      (ticket P C s B b * Real.exp (-(s/2)*a)) := by
  have k := F.k_pos
  have ap := hb.trans_le ha
  have s0 : 0 < s := (div_pos_iff_of_pos_right k).mp T'.r0
  let d := Real.exp (-(a/2)*F.k)
  have dp : 0 < d := Real.exp_pos _
  have d1 : d < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_mul,neg_lt_zero]; positivity)
  have dk : d * F.k ≤ 2/b := by
    unfold d
    rw [le_div_iff₀ hb, mul_assoc,neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left ha k.le, Real.add_one_le_exp (a/2*F.k)]
  let m := flood P B b
  have mp : (0 : ℝ) < m := by unfold m flood; positivity
  let w' t q := d * F.k * w t q / m
  have hw' (t q) : ‖w' t q‖ ≤ range P/2 := by
    simp only [w',norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp,
      abs_of_pos k,Complex.norm_natCast]
    rw [div_le_iff₀' mp]
    refine (mul_le_mul dk (hw t q) (norm_nonneg _) (by positivity)).trans ?_
    rw [← div_le_iff₀ (half_pos (range_pos P))]
    push_cast [m,flood]
    exact (Nat.lt_floor_add_one _).le
  have y (i) : ‖z i / d‖ ≤ d := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos dp,div_le_iff₀ dp]
    exact (hz i).trans_eq (by unfold d;rw [← Real.exp_add]; ring_nf)
  have p := T'.frequencies P dp.le d1 w' hw' (fun t => by
    obtain ⟨e,h⟩ := sym t; exact ⟨e, fun q => by simp [w',h,neg_div]⟩) y
  refine (Paid.mint x ghost).of_eq ((Paid.mint x ghost).pow p m) ?_ ?_
  · funext i
    rw [Pi.pow_apply, ← wave_power]
    apply congrArg wave
    funext q
    have mc : (m : ℂ) ≠ 0 := by exact_mod_cast mp.ne'
    have dc : (d : ℂ) ≠ 0 := by exact_mod_cast dp.ne'
    unfold w'
    field_simp
  · rw [ticket, mul_assoc, mul_assoc, show -(s/2)*a = -s*(a/2) by ring]
    gcongr
    exact rate_exp T'.C0 k s0 (half_pos hb) (by gcongr)

end GatePriceControl

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
