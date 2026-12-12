module

public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthLength
public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthMinor
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Coeff

/-! # Core volume argument

Growth of lengths from diamonds, augmentation, and determinant heights;
compare volume loss to preclude shallow kernel elements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth

open Filter IsLocalRing Arith Arith.Local

/-- Weight cap. -/
def D (x : ℕ) := x^10000

/-- Depth-scale, slightly larger to absorb logarithmic factors in the height estimate. -/
def N (x : ℕ) := D x * x

/-- Growth property at `x`: a lower bound with constants `c` (count)
and `L` (depth multiplier); `d` denotes number of diamond directions. -/
def Dense (d c L x : ℕ) (O T : Type) [CommRing O] [CommRing T] [Algebra O T]
    [IsLocalRing T] : Prop :=
  (D x : ℕ∞)^3 * (N x : ℕ∞)^(d+1) ≤
    (c : ℕ∞) * (2^d * Module.length O (T ⧸ maximalIdeal T ^ (L * N x)))

/-- Valuation budget (per depth and point), determined by:
* d: number of diamond directions
* c: count loss (good points times c ≥ box volume)
* h: height coefficient
* s: weight loss per insertion
-/
def fee (d c h s : ℕ) := 2*h*c + s*(d+1)

/-- Required diamond depth. -/
def depth (d c h s x : ℕ) := (fee d c h s + 1) * ((d+1) * N x)

/-- Depth multiplier used with the trace estimate. -/
def factor (d c h s : ℕ) (L : ℕ → ℕ) := L (fee d c h s + 1) * (d+1)

variable {p : Nat.Primes} {K : CoeffField p} [FiniteDimensional ℚ_[p] K]
variable {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J]
variable [CommRing T] [IsLocalRing T] [Algebra (integers K) T]

local notation "O" => integers K

variable {d c h s x u : ℕ}

/-- Synthesis of the growth lower bound. -/
theorem dense_of_trace (hx : 0 < x) (hd : Fintype.card J = d)
    (hu : depth d c h s x ≤ u)
    (L : ℕ → ℕ)
    (τ : T →ₗ[O] Lambda p u J O) (F : T)
    (hz : ∀ b k t, t ∈ maximalIdeal T ^ (L b * k) →
      τ (F^k * t) ∈ Lambda.ideal b ^ k)
    (hr : ∀ j : J, ∃ a b, ∀ t, g j ^ 2 * τ t = g j * τ (a*t) + τ (b*t))

    (ev : I → T →ₐ[O] OBar p) (μ : I → OBar p)
    (ha : ∀ t, algebraMap O (OBar p) (Lambda.aug (τ (F*t))) =
      ∑ i, μ i * ev i (F*t))
    (S : Finset I)
    (hc : D x ^ 3 ≤ c * S.card)
    (hw : ∀ i ∈ S, μ i * ev i F ∣ (p.val : OBar p)^s)
    (y : I → T)
    (he : (Matrix.of fun i j => ev i (y j)).det ∣ (p.val : OBar p)^(h * D x ^ 3 * N x)) :
    Dense d c (factor d c h s L) x O T := by
  let k := (d+1) * N x
  have hk : 0 < k := by unfold k N D; positivity
  let B := fee d c h s
  let M := Matrix.of fun i j => Lambda.aug (τ (F^k * (y i * y j)))
  let w := fun i => μ i * ev i (F^k)
  have hm (i j) : algebraMap O (OBar p) (M i j) =
      ∑ a, w a * (ev a (y i) * ev a (y j)) := by
    obtain ⟨z,hz'⟩ := dvd_pow_self F (Nat.ne_of_gt hk)
    unfold M w
    rw [Matrix.of_apply, hz', mul_assoc, ha]
    simp_rw [map_mul, mul_assoc]
  have hw' (i) (hi : i ∈ S) : w i ∣ (p.val : OBar p) ^ (s*k) := by
    unfold w
    rw [pow_mul _ s, map_pow]
    refine dvd_trans ?_ (pow_dvd_pow_of_dvd (hw i hi) k)
    rw [mul_pow]
    exact mul_dvd_mul (dvd_pow_self _ hk.ne') dvd_rfl
  obtain ⟨a,b,hab⟩ := minor_dvd_of_map M (Matrix.of fun i j => ev i (y j)) w hm S _ _ _ he hw'
  have hdet : (M.submatrix a b).det ∣
      (p.val : O) ^ (B * N x * Fintype.card (Fin S.card)) := by
    rw [Fintype.card_fin]
    refine dvd_trans hab (pow_dvd_pow _ ?_)
    calc
      _ ≤ h * (c * S.card) * N x * 2 + s*k*S.card := by gcongr
      _ = _ := by unfold B fee k; ring
  let v (i) := y (a i)
  let τ' : T →ₗ[O] (Fin S.card → Lambda p u J O) := LinearMap.pi fun i =>
    τ ∘ₗ LinearMap.mulLeft O (F^k) ∘ₗ LinearMap.mulLeft O (v i)
  have hz' (t) (ht : t ∈ maximalIdeal T ^ (factor d c h s L * N x)) (i) :
      τ' t i ∈ Lambda.ideal (B+1) ^ k := by
    rw [factor, mul_assoc] at ht
    exact hz _ _ (v i * t) (Ideal.mul_mem_left _ _ ht)
  have hr' (j) (t) : ∃ a b, ∀ i, g j ^ 2 * τ' t i = g j * τ' a i + τ' b i := by
    obtain ⟨r,s',e⟩ := hr j
    refine ⟨r*t,s'*t,fun i => ?_⟩
    change _ * τ (F^k * (v i * t)) =
      _ * τ (F^k * (v i * (r*t))) + τ (F^k * (v i * (s'*t)))
    rw [e, mul_left_comm r, mul_left_comm r, mul_left_comm s', mul_left_comm s']
  have hk' : (Fintype.card J + 1) * N x ≤ k := by rw [hd]
  have hh := diamond_length (Nat.cast_ne_zero.mpr p.2.ne_zero) (p_mem_maximalIdeal p K)
    hk' (show (B+1)*k ≤ u from hu) _ τ' hz' hr' (fun j => y (b j)) hdet
  rw [hd, Fintype.card_fin] at hh
  refine le_trans ?_ (mul_le_mul' le_rfl hh)
  rw [← mul_assoc]
  exact mul_le_mul' (by exact_mod_cast hc) le_rfl

/-- Power-counting contradiction: `D^3` exceeds a fixed multiple
of `x^9997 N^2` by one power. -/
private theorem exceeds (d c b L C : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      c * (2^d * (C * x^9997 * ((L+b+1)*N x)^(3+d+b))) <
        N x ^ b * (D x ^ 3 * N x ^ (d+1)) := by
  let A := c * (2^d * (C * (L+b+1)^(3+d+b)))
  filter_upwards [eventually_gt_atTop A] with x hx
  have hx' : 0 < x := (Nat.zero_le _).trans_lt hx
  have hN : 0 < N x := by unfold N D; positivity
  have ht : A * x^9997 * N x ^ 2 < D x ^ 3 := by
    calc
      _ < x * x^9997 * N x ^ 2 := by gcongr
      _ = _ := by unfold N D; ring
  rw [mul_pow]
  rw [show N x ^ (3+d+b) = N x ^ 2 * N x ^ (d+1) * N x ^ b by
    rw [← pow_add, ← pow_add]; congr 1; omega]
  calc
    _ = N x ^ b * (A * x^9997 * N x ^ 2 * N x ^ (d+1)) := by dsimp only [A]; ac_rfl
    _ < _ := by gcongr

/-- No shallow elements in kernels of framed surjections. -/
def Deep (R : CNL O) (b x : ℕ) (T : Type) [CommRing T] [Algebra O T] : Prop :=
  ∀ f : R →ₐ[O] MvPowerSeries (Fin b) T, Function.Surjective f →
    RingHom.ker f ≤ maximalIdeal R ^ (x^9997)

/-- Growth kernel conclusion, uniform for `x` large. -/
theorem eventually_deep [CNL.VolumeLoss] (d c b L : ℕ) (R : CNL O) [IsDomain R]
    (hi : Function.Injective (algebraMap O R))
    (hd : ringKrullDim R ≤ 4+d+b) :
    ∀ᶠ x : ℕ in atTop, ∀ (T : Type) [CommRing T] [IsLocalRing T] [Algebra O T],
      Dense d c L x O T → Deep R b x T := by
  obtain ⟨C,hC⟩ := CNL.VolumeLoss.bound R hi (3+d+b) (by
    refine hd.trans (le_of_eq ?_)
    push_cast
    rw [show (4 : WithBot ℕ∞) = 3 + 1 by norm_num]
    ac_rfl)
  filter_upwards [exceeds d c b L C, eventually_gt_atTop 0] with x h hx
  intro T _ _ _ hg f hf
  let P := (L+b+1) * N x
  have hP : L*N x + Fintype.card (Fin b) * N x ≤ P := by
    simp [P, add_mul]
  by_contra hn
  have lo := frame f hf (RingHom.ker f) le_rfl hP
  rw [Fintype.card_fin] at lo
  have hp := lo.trans (hC P (by unfold P N D; positivity) (x^9997) _ le_sup_right
    (fun hle => hn (le_sup_left.trans hle)))
  refine h.not_ge (Nat.cast_le (α := ℕ∞) |>.mp ?_)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (mul_le_mul' le_rfl hg) ?_
  rw [mul_left_comm, mul_left_comm _ (2^d)]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hp)

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
