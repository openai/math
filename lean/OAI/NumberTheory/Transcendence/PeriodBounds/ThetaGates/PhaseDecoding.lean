module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.SplitCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformShifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.BudgetTransfer

/-!
# Decoding the step and phase

Proof of the arithmetic correction lemmas for use with a Voyage.
Cf. Schanuel.EllipticReturn.Packing and Schanuel.PhaseTest.LatticeCode: we have a different mesh
and measurable exact exits here; the idea that one correction suffices
is similar (and we use it directly for the phase itself).
-/

@[expose] public section
noncomputable section

open Metric Filter Set
open scoped UpperHalfPlane BigOperators

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory
open CuspComparison

/-! ## Coarse information -/

lemma domino_coarse {N} (m n : ℕ) [NeZero m] [NeZero n] (h : N = m*n) :
    ∃ e : Plane (ZMod N) ≃ Plane (ZMod m) × Plane (ZMod n),
      ∀ s, pluck ((n:ℝ)⁻¹ • digit s) = token (e s).1 := by
  subst N
  refine ⟨(splitResiduePair m n).trans (Equiv.prodComm ..), fun s => ?_⟩
  rw [domino_dig m n s, smul_add, inv_smul_smul₀ (NeZero.ne _),
    add_comm, ← inc_token]
  exact pluck_add (frac_cell _) _

namespace Level

variable (l : Level) {P : ℕ}

lemma p_ne (h : P ∣ l.N) : NeZero P :=
  ⟨ne_of_gt (Nat.pos_of_dvd_of_pos h (NeZero.pos _))⟩

lemma q_ne (h : P ∣ l.N) : NeZero (l.N/P) :=
  ⟨ne_of_gt (Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h)
    (Nat.pos_of_dvd_of_pos h (NeZero.pos _)))⟩

lemma coarse_label (h : P ∣ l.N) :
    ∃ e : l.S ≃ Plane (ZMod (l.N/P)) × Plane (ZMod (P*l.M)),
      ∀ s, l.coarse P s = token (e s).1 := by
  have := l.p_ne h
  have := l.q_ne h
  obtain ⟨e,he⟩ := domino_coarse (N := l.N * l.M) (l.N/P) (P*l.M)
    (by rw [← mul_assoc, Nat.div_mul_cancel h])
  simp only [Nat.cast_mul] at he
  exact ⟨e,he⟩

lemma coarse_red (h : P ∣ l.N) {s t : l.S}
    (e : red (l.N/P) (l.coarse P s) = red (l.N/P) (l.coarse P t)) :
    l.coarse P s = l.coarse P t := by
  have := l.q_ne h
  obtain ⟨_,f⟩ := l.coarse_label h
  rw [f,f,red_token,red_token] at e
  rw [f,f,e]

/-- Equivalence splitting off the shifted reading. -/
def read_equiv (b : Frame) (n : l.F → Plane ℤ) : l.S ≃ l.A × l.F :=
  (l.split b).trans <|
    (Equiv.prodCongrRight fun f => Equiv.addRight (red _ (n f))).trans
      (Equiv.prodComm ..)

end Level

/-! ## PhaseTest projection -/

lemma basis_apply (τ : ℍ) (x) : basis τ x = Z τ x := rfl

namespace Radio

variable (l : Level) (b : Frame) (P : ℕ) (τ : ℍ) (β : Plane ℝ)

/-- Fixed part of the transported query. -/
def hum (s : l.S) : ℂ :=
  l.query P τ s - l.starts b τ (l.split b s).1 / (P : ℝ)

/-- Transport at hole centers. -/
def song (n : l.F → Plane ℤ) : l.S → ℂ :=
  recast P (fun s => (l.split b s).1) (hum l b P τ)
    (fun f => knotPoint τ β (n f))

lemma location (hp : P ∣ l.N) (n) (s : l.S) :
    ∃ z, inc (l.coarse P s) + (basis τ).symm (song l b P τ β n s) =
      (P:ℝ)⁻¹ • (digit (l.read b n s) + β - l.shift b)
        + ((l.N/P:ℕ):ℝ) • inc z := by
  have := l.p_ne hp
  have nz : (P:ℝ) ≠ 0 := NeZero.ne _
  have eN : (P:ℝ)*((l.N/P:ℕ):ℝ) = l.N := by exact_mod_cast Nat.mul_div_cancel' hp
  let f := (l.split b s).1
  obtain ⟨z₁,e₁⟩ := l.split_eq b nz s
  obtain ⟨z₂,e₂⟩ := (red_eq_digit (u := token (l.split b s).2 + n f)
    (a := l.read b n s)).mp (by rw [red_add, red_token]; rfl)
  rw [inc_add, inc_token] at e₂
  refine ⟨z₁ + z₂, smul_right_injective _ nz ?_⟩
  dsimp only
  have eq : (basis τ).symm (l.query P τ s) =
      l.spos P s - inc (l.coarse P s) := (basis τ).symm_apply_apply _
  have lift x : (basis τ).symm (Z τ x / (P:ℝ)) = (P:ℝ)⁻¹ • x := by
    rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_smul,
      ← basis_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [song, recast, hum, Level.starts, knotPoint, map_add, map_sub, eq, lift, lift,
    ← add_assoc, ← add_sub_assoc, add_sub_cancel,
    smul_add, smul_sub, smul_inv_smul₀ nz, smul_inv_smul₀ nz, smul_add,
    smul_inv_smul₀ nz, smul_smul, eN, inc_add, smul_add]
  rw [eq_sub_iff_add_eq.mpr e₁, eq_sub_iff_add_eq.mpr e₂.symm]
  dsimp [f]
  abel

/-- Step and transported query at hole centers are determined by
reading and one small correction. Indeed viewing the query in plane
coordinates, adding the step gives a quantity determined by the reading
modulo N/P. So resolving the floor ambiguity suffices for both. -/
lemma decipher (hp : P ∣ l.N) (n) {s t : l.S} (hr : l.read b n s = l.read b n t)
    (hj : pluck ((basis τ).symm (song l b P τ β n s)) =
      pluck ((basis τ).symm (song l b P τ β n t))) :
    l.coarse P s = l.coarse P t ∧ song l b P τ β n s = song l b P τ β n t := by
  obtain ⟨z,h⟩ := location l b P τ β hp n s
  obtain ⟨w,g⟩ := location l b P τ β hp n t
  let u s := (basis τ).symm (song l b P τ β n s)
  obtain ⟨e,d⟩ := pluck_red (n := l.N/P) (u := l.coarse P s) (y := l.coarse P t)
    (tidbit_unitCell (u s)) (tidbit_unitCell (u t)) (z-w) (by
      unfold residualCoordinate u
      rw [hj, ← add_sub_assoc, ← add_sub_assoc, h, g, hr, inc_sub, smul_sub _ (inc z)]
      abel)
  refine ⟨l.coarse_red hp e, (basis τ).symm.injective ?_⟩
  unfold residualCoordinate u at d
  rwa [hj, sub_left_inj] at d

end Radio

/-! ## Bounds -/

lemma norm_Z_cell {τ : ℍ} {B : ℝ}
    (h : ‖(basis τ).toContinuousLinearMap‖ ≤ B) {u} (hu : unitCell u) :
    ‖Z τ u‖ ≤ B :=
  ((basis τ).toContinuousLinearMap.le_opNorm _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) (unitCell_norm hu)).trans h

lemma Level.starts_norm (l : Level) (b) {τ : ℍ} {B : ℝ}
    (h : ‖(basis τ).toContinuousLinearMap‖ ≤ B) (f) :
    ‖l.starts b τ f‖ ≤ B := norm_Z_cell h (l.coord_cell b f)

lemma budget_expect {X : Type} [Fintype X] {w : Circle → X → ℝ} {r : X → ℝ}
    (h : ∀ x, Budget (fun ζ => w ζ x) (r x)) :
    Budget (fun ζ => 𝔼 x, w ζ x) (𝔼 x, r x) := by
  simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (Budget.sum h _).mul (by positivity)

lemma budget_expect_const {X : Type} [Fintype X] [Nonempty X]
    {w : Circle → X → ℝ} {r : ℝ} (h : ∀ x, Budget (fun ζ => w ζ x) r) :
    Budget (fun ζ => 𝔼 x, w ζ x) r := by
  simpa using budget_expect h

namespace Radio

variable {l : Level} {b : Frame} {P : ℕ} {τ : ℍ} {B : ℝ}
lemma hum_le (hP : 1 ≤ (P:ℝ)) (h : ‖(basis τ).toContinuousLinearMap‖ ≤ B) (s : l.S) :
    ‖hum l b P τ s‖ ≤ B+B := by
  refine (norm_sub_le ..).trans (add_le_add
    (norm_Z_cell h (tidbit_unitCell (l.spos P s))) ?_)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (div_le_self (norm_nonneg _) hP).trans (l.starts_norm b h _)

def chip (B : ℝ) (a : ℂ) := ((B+1)*(1 + ‖a‖))^2

lemma chip_ge (hB : 0 ≤ B) (a : ℂ) : 1 ≤ chip B a := by
  unfold chip
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) (by simp))

lemma chip_price (h : ‖(basis τ).symm.toContinuousLinearMap‖ ≤ B) {a p : ℂ}
    (d : dist a p ≤ 1) :
    ‖p‖^2 ≤ chip B a ∧ ‖inc (pluck ((basis τ).symm p))‖^2 ≤ chip B a := by
  have hB := (norm_nonneg _).trans h
  have hp : ‖p‖ ≤ 1 + ‖a‖ := by
    rw [← dist_zero_right, ← dist_zero_right a]
    exact (dist_triangle p a 0).trans (add_le_add ((dist_comm ..).le.trans d) le_rfl)
  constructor
  · exact pow_le_pow_left₀ (norm_nonneg _)
      (hp.trans (le_mul_of_one_le_left (by positivity) (by linarith))) _
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [eq_sub_of_add_eq' (tidbit_add _), add_mul, one_mul]
    exact (norm_sub_le ..).trans (add_le_add
      (((basis τ).symm.toContinuousLinearMap.le_opNorm p).trans
        (mul_le_mul h hp (norm_nonneg _) hB))
      ((unitCell_norm (tidbit_unitCell _)).trans (by simp)))

lemma chip_budget (B : ℝ) {a : Circle → ℂ} {L : ℝ}
    (h : Budget (fun ζ => ‖a ζ‖^2) L) :
    Budget (fun ζ => chip B (a ζ)) ((B+1)^2 * (2 * (1 + L))) := by
  refine ((((Budget.const 1).add h).mul (by norm_num)).mul (by positivity)).mono fun ζ => ?_
  rw [chip, mul_pow]
  exact mul_le_mul_of_nonneg_left (add_sq_le.trans (by rw [one_pow])) (sq_nonneg _)
variable {β : Plane ℝ} {k R C A : ℝ}

def meanSquaredOffset (l : Level) : ℝ := 𝔼 s : l.S, ‖inc (token s)‖^2

lemma static_nonneg (l) : 0 ≤ meanSquaredOffset l := Finset.expect_nonneg fun _ _ => sq_nonneg _

def epsilon (l) := (1 + meanSquaredOffset l)⁻¹

lemma epsilon_pos (l) : 0 < epsilon l :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (static_nonneg l))

def cap (A B C : ℝ) :=
  max 1 ((B+1)^2 * (2 * (1 + packet (A^2) C (B+B))) + 1)

lemma tune (hp : P ∣ l.N) (hk : 1 ≤ k) (hA : Real.sqrt k ≤ A * P)
    (h : ‖(basis τ).toContinuousLinearMap‖ ≤ B)
    (g : ‖(basis τ).symm.toContinuousLinearMap‖ ≤ B)
    (v : Voyage τ β k R (l.starts b τ)) (hv : Fair v C (epsilon l)) :
    Nonempty (l.Audible b P τ v.knot k (cap A B C)) := by
  have hB := (norm_nonneg _).trans h
  have := l.p_ne hp
  have hP : 1 ≤ (P:ℝ) := by exact_mod_cast NeZero.one_le
  have rate : k / (P:ℝ)^2 ≤ A^2 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    exact (Real.sqrt_le_iff.mp hA).2
  let f s := (l.split b s).1
  let e := hum l b P τ
  let u := recast P f e
  let a := u ∘ v.last
  let price ζ := 𝔼 s, chip B (a ζ s)
  let noise := v.hitᶜ.indicator fun _ => meanSquaredOffset l
  have budget : Budget (fun ζ => price ζ + noise ζ) (cap A B C) := by
    refine (Budget.add ?_ ?_).weaken (le_max_right ..)
    · exact budget_expect_const fun s =>
        chip_budget _ (recast_budget (f := f) (e := e) hv hk rate (hum_le hP h) s)
    · refine (Budget.event v.hit_meas.compl hv.cost (static_nonneg l)).weaken ?_
      have := static_nonneg l
      rw [epsilon, inv_mul_le_iff₀ (by positivity)]
      simp
  obtain ⟨d,i,m,budget⟩ := budget
  refine ⟨⟨u ∘ v.ship, a, recast_hol, trace_comp v.trace (recast_lip hP), ?_,
    d, i, m, fun ζ => ?_⟩⟩
  · rw [Function.comp_apply, v.center]
    exact funext fun _ => sub_add_cancel ..
  have low : 1 ≤ price ζ := Finset.le_expect Finset.univ_nonempty fun _ _ => chip_ge hB _
  have upper : price ζ ≤ d ζ := by
    refine (le_add_of_nonneg_right ?_).trans (budget ζ)
    exact indicator_nonneg (fun _ _ => static_nonneg _) _
  refine ⟨low.trans upper, ?_⟩
  by_cases hit : ζ ∈ v.hit
  · let p := song l b P τ β (v.knot ζ)
    have near s : dist (a ζ s) (p s) ≤ Real.exp (-2*k) :=
      (recast_dist (f := f) (e := e) hP (v.last ζ) (nodes v ζ) s).trans (v.success ζ hit _)
    have cp s := chip_price g ((near s).trans (Real.exp_le_one_iff.mpr (by linarith)))
    exact ⟨fun s => pluck ((basis τ).symm (p s)), p,
      fun _ _ => decipher l b P τ β hp _,
      (Finset.expect_le_expect (fun s _ => (cp s).2)).trans upper,
      (Finset.expect_le_expect (fun s _ => (cp s).1)).trans upper, near⟩
  · -- failure: full label and actual boundary point
    refine ⟨token, a ζ, fun s t _ h => ?_, ?_, ?_, by simp [Real.exp_nonneg]⟩
    · have eq : s = t := by rw [← red_token s, ← red_token t, h]
      rw [eq]; exact ⟨rfl,rfl⟩
    · change meanSquaredOffset l ≤ d ζ
      have e : noise ζ = meanSquaredOffset l := indicator_of_mem (show ζ ∈ v.hitᶜ from hit) _
      rw [← e]
      exact (le_add_of_nonneg_left (zero_le_one.trans low)).trans (budget ζ)
    · exact le_trans (Finset.expect_le_expect fun _ _ => (chip_price g (by simp)).1) upper

theorem phaseDecoding_holds [UniformLatticeExcursions] : UniformArithmeticCorrection where
  ok K hK D hD A := by
    obtain ⟨B,hB,z⟩ := basis_bound hK
    obtain ⟨C,-,fair⟩ := UniformLatticeExcursions.fair K hK D hD B
    refine ⟨cap A B C, le_max_left .., fun l k hk P hp hA => ?_⟩
    filter_upwards [fair k hk (ι := l.F) (epsilon l) (epsilon_pos _)] with R h τ hτ β hβ b v
    obtain ⟨x,y⟩ := z τ hτ
    exact tune hp hk hA x y v (h τ hτ β hβ _
      (fun f => (l.starts_norm b x f).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hk))) v)

theorem of_prerequisites [UniformArithmeticCorrection] : ArithmeticCorrectionLaws where
  ok K hK β A := by
    obtain ⟨C,c,h⟩ := UniformArithmeticCorrection.ok K hK {β} isCompact_singleton A
    exact ⟨C,c,fun l k hk P hp hA =>
      (h l k hk P hp hA).mono fun _ g τ hτ => g τ hτ β rfl⟩
  uniform l P h := by
    have := l.q_ne h
    obtain ⟨e,f⟩ := l.coarse_label h
    refine ⟨e, fun s t => ?_⟩
    have i : Function.Injective (token (n := l.N/P)) :=
      Function.LeftInverse.injective red_token
    rw [f, f, i.eq_iff]
  uniform_read l b n := ⟨l.read_equiv b n, fun _ => rfl⟩

end Radio

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
