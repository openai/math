module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Group

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT


open XL.Auto

section

variable {G H : Type*} [Monoid G] [Monoid H]

/-- Ordered product `x * σ x * ... * σ^[n-1] x`. -/
def bfold (σ : G → G) (n : ℕ) (x : G) : G :=
  ((List.range n).map fun i => σ^[i] x).prod

theorem bfold_zero (σ : G → G) (x : G) : bfold σ 0 x = 1 := by simp [bfold]

theorem bfold_succ (σ : G → G) (n : ℕ) (x : G) :
    bfold σ (n+1) x = bfold σ n x * σ^[n] x := by
  simp [bfold, List.range_succ]

theorem bfold_succ' (σ : G → G) (n : ℕ) (x : G) :
    bfold σ (n+1) x = x * bfold σ n (σ x) := by
  induction n with
  | zero => simp [bfold_succ, bfold_zero]
  | succ n ih => rw [bfold_succ, ih, bfold_succ σ n, Function.iterate_succ_apply, mul_assoc]

theorem bfold_one (σ : G → G) (x : G) : bfold σ 1 x = x := by
  rw [bfold_succ', bfold_zero, mul_one]

theorem bfold_fixed {σ : G → G} {x : G} (hx : σ x = x) (n : ℕ) :
    bfold σ n x = x^n := by
  induction n with
  | zero => rw [bfold_zero, pow_zero]
  | succ n ih => rw [bfold_succ', hx, ih, pow_succ']

variable {F : Type*} [FunLike F G H] [MonoidHomClass F G H]

theorem map_bfold (f : F) {σ : G → G} {τ : H → H}
    (h : ∀ y, f (σ y) = τ (f y)) (n : ℕ) (x : G) :
    f (bfold σ n x) = bfold τ n (f x) := by
  induction n generalizing x with
  | zero => rw [bfold_zero, map_one, bfold_zero]
  | succ n ih => rw [bfold_succ', map_mul, ih, h, bfold_succ']

variable {S : Type*} [FunLike S G G] [MonoidHomClass S G G]

theorem bfold_map_self (σ : S) (n : ℕ) (x : G) :
    bfold σ n (σ x) = σ (bfold σ n x) :=
  (map_bfold σ (fun _ => rfl) n x).symm

theorem bfold_rotate (σ : S) (n : ℕ) (x : G) :
    x * σ (bfold σ n x) = bfold σ n x * σ^[n] x := by
  rw [← bfold_map_self, ← bfold_succ', bfold_succ]

theorem bfold_intertwine (σ : S) {x y g : G} (h : g * y = x * σ g) (n : ℕ) :
    g * bfold σ n y = bfold σ n x * σ^[n] g := by
  induction n with
  | zero => simp [bfold_zero]
  | succ n ih =>
    rw [bfold_succ', bfold_succ', ← mul_assoc, h, mul_assoc, bfold_map_self, ← map_mul,
      ih, map_mul, ← bfold_map_self, Function.iterate_succ_apply', mul_assoc]

theorem bfold_mul (σ : S) (x y : G) (h : ∀ i j : ℕ, Commute (σ^[i] y) (σ^[j] x))
    (n : ℕ) : bfold σ n (x*y) = bfold σ n x * bfold σ n y := by
  induction n generalizing x y with
  | zero => simp [bfold_zero]
  | succ n ih =>
    have cc (m : ℕ) : Commute y (bfold σ m (σ x)) := by
      induction m with
      | zero => rw [bfold_zero]; exact Commute.one_right _
      | succ m ih => rw [bfold_succ]; exact ih.mul_right (h 0 (m+1))
    rw [bfold_succ', map_mul, ih _ _ (fun i j => h (i+1) (j+1)), bfold_succ', bfold_succ',
      mul_assoc, (cc n).left_comm, mul_assoc]

@[fun_prop]
theorem continuous_bfold [TopologicalSpace G] [ContinuousMul G] {σ : G → G}
    (h : Continuous σ) (n : ℕ) : Continuous (bfold σ n) := by
  induction n with
  | zero => exact continuous_const.congr fun x => (bfold_zero σ x).symm
  | succ n ih =>
    exact (continuous_id.mul (ih.comp h)).congr (fun x => (bfold_succ' σ n x).symm)

end

theorem bfold_comm {G : Type*} [CommMonoid G] (σ : G → G) (n : ℕ) (x : G) :
    bfold σ n x = ∏ i ∈ Finset.range n, σ^[i] x := by
  induction n with
  | zero => simp [bfold_zero]
  | succ n h => rw [bfold_succ, h, Finset.prod_range_succ]

theorem bfold_action {G S : Type*} [Group G] [FunLike S G G] [MonoidHomClass S G G]
    (σ : S) (n : ℕ) (x g : G) :
    bfold σ n (g⁻¹ * x * σ g) = g⁻¹ * bfold σ n x * σ^[n] g := by
  rw [mul_assoc _ (bfold ..), eq_inv_mul_iff_mul_eq]
  exact bfold_intertwine σ (by rw [← mul_assoc, mul_inv_cancel_left]) n

variable {R S : Type*} [CommRing R] [CommRing S]

def traceDet (x : GL2 R) : R × R := (x.a + x.d, x.det)

@[fun_prop]
theorem continuous_traceDet [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (traceDet (R := R)) := by
  unfold traceDet
  fun_prop

theorem traceDet_map (f : R →+* S) (x : GL2 R) :
    traceDet (GL2.map f x) = Prod.map f f (traceDet x) := by simp [traceDet]

theorem traceDet_mul (x y : GL2 R) : traceDet (x*y) = traceDet (y*x) := by
  apply Prod.ext <;> simp [traceDet] <;> ring

theorem traceDet_conj (g x : GL2 R) : traceDet (g⁻¹*x*g) = traceDet x := by
  rw [traceDet_mul, mul_inv_cancel_left]

theorem traceDet_scalar (u : Rˣ) (x : GL2 R) :
    traceDet (GL2.scalar u * x) = ((u : R) * (traceDet x).1, (u : R)^2 * (traceDet x).2) := by
  simp [traceDet, mul_add]

variable (σ : R →+* R)

theorem iterate_glmap (n : ℕ) (x : GL2 R) :
    (GL2.map σ)^[n] x = GL2.map (σ ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl

theorem iterate_glmap_fixed {n : ℕ} (h : ∀ x, σ^[n] x = x) (g : GL2 R) :
    (GL2.map σ)^[n] g = g := by
  rw [iterate_glmap]
  ext <;> simp [RingHom.coe_pow, h]

theorem bfold_traceDet_action {n : ℕ} (h : ∀ x, σ^[n] x = x) (x g : GL2 R) :
    traceDet (bfold (GL2.map σ) n (g⁻¹ * x * GL2.map σ g)) =
      traceDet (bfold (GL2.map σ) n x) := by
  rw [bfold_action, iterate_glmap_fixed σ h, traceDet_conj]

theorem bfold_traceDet_mul {n : ℕ} (h : ∀ x, σ^[n] x = x) (x y : GL2 R) :
    traceDet (bfold (GL2.map σ) n (x * y)) =
      traceDet (bfold (GL2.map σ) n (y * GL2.map σ x)) := by
  rw [← bfold_traceDet_action σ h (x*y) x, inv_mul_cancel_left]

theorem bfold_traceDet_fixed {n : ℕ} (h : ∀ x, σ^[n] x = x) (g : GL2 R) :
    Prod.map σ σ (traceDet (bfold (GL2.map σ) n g)) =
      traceDet (bfold (GL2.map σ) n g) := by
  rw [← traceDet_map, ← bfold_map_self]
  simpa using (bfold_traceDet_mul σ h g 1).symm

theorem bfold_scalar_mul (n : ℕ) (z : Rˣ) (x : GL2 R) :
    bfold (GL2.map σ) n (GL2.scalar z * x) =
      GL2.scalar (bfold (Units.map σ) n z) * bfold (GL2.map σ) n x := by
  rw [map_bfold GL2.scalar (τ := GL2.map σ) (fun z => (GL2.map_scalar ..).symm),
    bfold_mul]
  intro i j
  rw [iterate_glmap σ j, GL2.map_scalar]
  exact (GL2.scalar_commute ..).symm

theorem glmap_bfold {τ : S →+* S} (f : R →+* S)
    (h : ∀ x, f (σ x) = τ (f x)) (n : ℕ) (g : GL2 R) :
    GL2.map f (bfold (GL2.map σ) n g) = bfold (GL2.map τ) n (GL2.map f g) :=
  map_bfold _ (fun _ => by ext <;> simp [h]) _ _

end OAI.NumberTheory.RankCircuits.LT
