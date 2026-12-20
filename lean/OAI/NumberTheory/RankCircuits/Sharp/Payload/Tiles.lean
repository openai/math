module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Intervals

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


namespace Stage

variable [NumberField K] (s : Stage K)

/-- Number of coarse (tile) bits per real coordinate. -/
def J := ⌈20 * s.R⌉₊

lemma Jlo : 20 * s.R ≤ s.J := Nat.le_ceil _

lemma Jhi : (s.J : ℝ) ≤ 21 * s.R :=
  (Nat.ceil_lt_add_one (show 0 ≤ 20 * s.R by linarith [s.R0])).le.trans
    (by linarith [s.highR])

/-- Fine-scale log width. -/
def fine := s.W - s.J * log 2

lemma fine_big : 79 * s.R ≤ s.fine := by
  have h := (mul_le_of_le_one_right (Nat.cast_nonneg s.J) ln2_up).trans s.Jhi
  unfold fine
  linarith [s.wide]

lemma fine_small : s.fine ≤ s.W - 10 * s.R := by
  unfold fine
  have h := mul_le_mul_of_nonneg_left ln2_dn (Nat.cast_nonneg s.J)
  linarith [s.Jlo]

def loss := exp (-3 * s.g)
def side := exp (s.fine - s.loss) + 2 * HR.rad K
def roundErr := dim K * (s.J * HR.rad K)

lemma err_nonneg : 0 ≤ s.roundErr := by
  have hr := HR.rad_pos K
  have hd : 0 < dim K := by linarith [dim_ge (K := K)]
  unfold roundErr
  positivity

lemma room : s.roundErr + s.side/2 < exp s.fine / 2 := by
  have hr := HR.rad_pos K
  have hh : s.H ≤ exp s.R :=
    s.HR_le.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have herr : s.roundErr ≤ exp (23 * s.R) := by
    have hj : (s.J : ℝ) ≤ exp (21 * s.R) := by
      linarith [s.Jhi, add_one_le_exp (21*s.R)]
    calc
      s.roundErr ≤ exp s.R * (exp (21*s.R) * exp s.R) :=
        mul_le_mul (s.highD.trans hh)
          (mul_le_mul hj (s.highRad.trans hh) hr.le (exp_pos _).le) (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add, ← exp_add]; ring_nf
  have hup : s.loss ≤ 1 := exp_le_one_iff.mpr (by linarith [s.g0])
  have hgap : exp (40*s.R) + exp (s.fine - s.loss) ≤ exp s.fine := by
    have h : exp (40*s.R) ≤ s.loss * exp (s.fine - s.loss) := by
      change _ ≤ exp (-3*s.g) * _
      rw [← exp_add, exp_le_exp]
      linarith [s.fine_big, s.gP, s.PR, s.highR]
    calc
      _ ≤ (s.loss+1)*exp (s.fine - s.loss) := by linarith
      _ ≤ exp s.loss * _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  have h1 : 5 * exp (23 * s.R) ≤ exp (40*s.R) := soak (by linarith [s.highR])
  have h2 : 5 * exp s.R ≤ exp (40*s.R) := soak (by linarith [s.highR])
  unfold side
  linarith [exp_pos (40*s.R), s.highRad.trans hh]

def alphabet := HR.ball (K := K) 0 s.side

lemma abundant : s.alphabet.Nonempty ∧
    dim K * (s.fine - s.loss) - dim K * rdLog K / 2 ≤ log s.alphabet.card := by
  simpa only [alphabet, HR.ball, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, arch_count, dim] using HR.box_lower (K := K) 0
    (fun _ => s.side) (fun _ => s.fine - s.loss) (fun _ => le_refl _)

instance : Nonempty s.alphabet := s.abundant.1.to_subtype

lemma little (y : s.alphabet) (σ : Arch K) :
    |har σ y| ≤ s.side/2 := by simpa using HR.mem_ball.mp y.prop σ

open scoped Classical in
def target (τ : Arch K) (i : Fin s.J) (b : Bool) (σ : Arch K) :=
  if τ = σ then step s.W i.val b else 0

def stone (τ : Arch K) (i : Fin s.J) (b : Bool) : 𝓞 K :=
  HR.approx (s.target τ i b)

/-- Tile signs. -/
abbrev Map := Arch K → Fin s.J → Bool

def boost (a : s.Map) (y : s.alphabet) :=
  (∑ τ, ∑ i, s.stone τ i (a τ i)) + y.val

lemma in_tile (a : s.Map) (y : s.alphabet) (σ : Arch K) :
    Inside s.W (a σ) (har σ (s.boost a y)) := by
  classical
  have ax : axis s.W (a σ) = ∑ τ, ∑ i, s.target τ i (a τ i) σ := by
    rw [Finset.sum_comm]
    simp [axis, target]
  unfold Inside boost
  rw [map_add, add_sub_right_comm, ax]
  apply (abs_add_le ..).trans_lt
  apply lt_of_le_of_lt _ s.room
  refine add_le_add ?_ (s.little y σ)
  have h : s.roundErr = ∑ _τ : Arch K, ∑ _i : Fin s.J, HR.rad K := by
    simp [roundErr, arch_count]
  simp only [map_sum, ← Finset.sum_sub_distrib, h]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun τ _ =>
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => HR.approx_close ..))

lemma boost_cube (a : s.Map) (y : s.alphabet) : Cube s.W (s.boost a y) :=
  fun σ => (s.in_tile a y σ).small.le

lemma boost_inj {a a' : s.Map} {y y' : s.alphabet} (h : s.boost a y = s.boost a' y') :
    a = a' ∧ y = y' := by
  have : a = a' := by
    funext σ
    exact (s.in_tile a y σ).unique (by rw [h]; exact s.in_tile a' y' σ)
  subst a'
  exact ⟨rfl, Subtype.ext (add_left_cancel h)⟩

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
