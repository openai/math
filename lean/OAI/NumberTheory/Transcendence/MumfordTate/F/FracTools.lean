module

public import OAI.NumberTheory.Transcendence.Torsion.Components
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Lift
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Field.Rat

/-!
# Fractional lifts and packed sets for the Frobenius argument
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F
open Matrix

variable {ℓ : Nat.Primes}
variable {I J : Type} [Fintype I] [Fintype J]

def frac (ℓ : Nat.Primes) : (I → ℚ_[ℓ]) →+ (I → QZ) where
  toFun x := QZ.frac ℓ ∘ x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def Lift (ℓ : Nat.Primes) (x : I → ℚ_[ℓ]) (w : I → ℚ) : Prop :=
  QZ.mk ∘ w = frac ℓ x

omit [Fintype J] in
lemma frac_of_mv (A : Matrix J I ZHat) (x : I → ℚ_[ℓ]) :
    frac ℓ (A.map (ZHat.localMap ℓ) *ᵥ x) = mv A (frac ℓ x) :=
  QZ.frac_mv ..

lemma frac_eq (x y : I → ℚ_[ℓ]) :
    frac ℓ x = frac ℓ y ↔ ‖x-y‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one, funext_iff]
  exact forall_congr' fun _ => QZ.frac_eq ..

lemma frac_torsion (x : I → ℚ_[ℓ]) (N : ℕ) :
    (ℓ.val ^ N) • frac ℓ x = 0 ↔ ‖x‖ ≤ (ℓ.val : ℝ) ^ N := by
  rw [← map_nsmul, ← map_zero (frac ℓ), frac_eq, sub_zero,
    ← Nat.cast_smul_eq_nsmul (R := ℚ_[ℓ]), norm_smul, Nat.cast_pow,
    norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.mpr ℓ.2.pos) N), mul_one]

namespace Lift

variable {x y : I → ℚ_[ℓ]} {w z : I → ℚ}

lemma error (h : Lift ℓ x w) :
    ‖(algebraMap ℚ ℚ_[ℓ] ∘ w) - x‖ ≤ 1 := by
  rw [← frac_eq]
  ext a
  change QZ.frac ℓ (w a) = QZ.frac ℓ (x a)
  rw [QZ.frac_ratCast, show QZ.mk (w a) = QZ.frac ℓ (x a) from congrFun h a,
    QZ.component_frac, ite_eq_left rfl]

omit [Fintype I] in
lemma sub (h : Lift ℓ x w) (h' : Lift ℓ y z) : Lift ℓ (x-y) (w-z) := by
  unfold Lift at *
  rw [map_sub, ← h, ← h']
  exact funext fun _ => map_sub _ _ _

lemma exists_lift (x : I → ℚ_[ℓ]) : ∃ w, Lift ℓ x w ∧ ‖w‖ ≤ 1 :=
  ⟨QZ.rep ∘ frac ℓ x, funext (fun _ => QZ.mk_rep _),
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => (QZ.norm_rep_lt_one _).le⟩

omit [Fintype J] in
lemma mat (h : Lift ℓ x w) (A : Matrix J I ℚ) (Ai : Matrix J I ℤ)
    (hA : Ai.map (Int.castRingHom ℚ) = A) :
    Lift ℓ (A.map (algebraMap ℚ ℚ_[ℓ]) *ᵥ x) (A *ᵥ w) := by
  subst A
  rw [Lift, ← mv_mk, h]
  rw [Matrix.map_map, ← mv_eq_mulVec, ← RingHom.coe_comp,
    Subsingleton.elim ((algebraMap ℚ ℚ_[ℓ]).comp (Int.castRingHom ℚ)) (Int.castRingHom _), mv_intCast]
  exact (mv_intCast_map (QZ.frac ℓ) _ _).symm

end Lift

lemma clear_mat (A : Matrix J I ℚ) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ B : Matrix J I ℤ, B.map (Int.castRingHom ℚ) = c • A := by
  obtain ⟨b,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun p : J × I => A p.1 p.2)
  choose g hg using h
  refine ⟨b.val, Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero b.property),
    Matrix.of (fun j i => g (j,i)), ?_⟩
  ext j i
  simpa [zsmul_eq_mul] using hg (j,i)

private lemma points (I : Type) [Fintype I] (ℓ : Nat.Primes) (N : ℕ) :
    ∃ x : (I → ZMod (ℓ.val^N)) → I → ℚ_[ℓ],
      (∀ i, ‖x i‖ ≤ (ℓ.val : ℝ)^N) ∧ ∀ i j, ‖x i - x j‖ ≤ 1 → i = j := by
  let x (i : I → ZMod (ℓ.val^N)) (a) : ℚ_[ℓ] :=
    QZ.rep (QZ.ofZMod _ (i a))
  have hx (i) : frac ℓ (x i) = QZ.ofZMod _ ∘ i := by
    ext a
    change QZ.frac ℓ (QZ.rep (QZ.ofZMod _ (i a))) = _
    rw [QZ.frac_ratCast, QZ.mk_rep]
    exact QZ.component_eq_of_prime_pow ℓ (QZ.nsmul_ofZMod _ _)
  refine ⟨x, fun i => ?_, fun i j h => ?_⟩
  · rw [← frac_torsion, hx]
    exact QZ.nsmul_ofZMod_vec i
  · rw [← frac_eq, hx, hx] at h
    exact funext fun a => QZ.injective_ofZMod _ (congrFun h a)

private lemma small_set (J : Type) [Fintype J] {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℕ, ∀ (k : ℕ) (S : Type) [Fintype S] [Nonempty S], b*k ≤ Fintype.card S →
      ∀ w : S → J → ℚ, (∀ i, ‖w i‖ ≤ 1) →
      ∃ u : Fin k ↪ S, ∀ i j, ‖w (u i) - w (u j)‖ ≤ ε := by
  classical
  obtain ⟨s,-,hf,h⟩ :=
    (isCompact_closedBall (0 : J → ℝ) 1).finite_cover_balls (half_pos he)
  have := hf.fintype
  refine ⟨Fintype.card s, ?_⟩
  intro k S _ _ hc w hw
  let v i j : ℝ := w i j
  have this (i) : ∃ a : s, dist (v i) a.val < ε/2 := by
    obtain ⟨a,h'⟩ := Set.mem_iUnion.mp (h (show v i ∈ _ from Metric.mem_closedBall.mpr
      ((dist_zero_right (v i)).le.trans (hw i))))
    obtain ⟨ha,h'⟩ := Set.mem_iUnion.mp h'
    exact ⟨⟨a,ha⟩,h'⟩
  choose f hf using this
  have : Nonempty s := Nonempty.map f inferInstance
  obtain ⟨a,ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f hc
  rw [← Fintype.card_subtype, ← Fintype.card_fin k] at ha
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le ha
  refine ⟨u.trans (Function.Embedding.subtype _), fun i j => ?_⟩
  have hi (i) : dist (v (u i)) a.val < ε/2 := by
    have hi := hf (u i)
    rwa [(u i).property] at hi
  rw [← dist_eq_norm]
  exact (dist_triangle_right (v (u i)) (v (u j)) a.val).trans
    ((add_lt_add (hi i) (hi j)).le.trans (add_halves _).le)

lemma bound_loc (f : (I → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (J → ℚ_[ℓ])) :
    ∃ C, 0 < C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖ :=
  f.toContinuousLinearMap.isBoundedLinearMap.bound

variable {M : Type} [AddCommGroup M] [Module ℚ_[ℓ] M]

private lemma threshold
    (f : (I → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (J → ℚ_[ℓ]))
    (test : (J → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] M)
    (hi : Function.Injective (test ∘ₗ f)) :
    ∃ C, 0 < C ∧ ∀ x w, Lift ℓ (f x) w →
      test (algebraMap ℚ _ ∘ w) = 0 → ‖x‖ ≤ C := by
  obtain ⟨g,hg⟩ := (test ∘ₗ f).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨C,hC,H⟩ := bound_loc (g ∘ₗ test)
  refine ⟨C,hC,fun x w hw ht => ?_⟩
  have he : ‖f x - algebraMap ℚ _ ∘ w‖ ≤ 1 := (norm_sub_rev ..).le.trans hw.error
  have h := (H _).trans ((mul_le_mul_of_nonneg_left he hC.le).trans (mul_one C).le)
  have hx : g (test (f x)) = x := DFunLike.congr_fun hg x
  rwa [LinearMap.comp_apply, map_sub, ht, sub_zero, hx] at h

/-- Our interpolation scales. -/
def scale (ℓ : Nat.Primes) (d N : ℕ) : ℕ := (ℓ.val^N)^d

lemma scale_pos (ℓ : Nat.Primes) (d N : ℕ) : 0 < scale ℓ d N :=
  pow_pos (pow_pos ℓ.2.pos _) _

lemma scale_ge {d : ℕ} (hd : 0 < d) (N : ℕ) :
    ℓ.val ^ N ≤ scale ℓ d N :=
  (pow_one _).ge.trans (pow_le_pow_right₀ (pow_pos ℓ.2.pos _) hd)

open Filter in
lemma tendsto_scale (ℓ : Nat.Primes) {d : ℕ} (hd : 0 < d) :
    Tendsto (scale ℓ d) atTop atTop :=
  tendsto_atTop_mono (scale_ge hd) (tendsto_pow_atTop_atTop_of_one_lt ℓ.2.one_lt)

/-- Local vectors with tiny fractional lifts detecting many test values.

The test has rank at least d. We pack a d-dimensional ball, inflate
the radius by a constant to ensure separation even allowing local
lattice errors, lift the corresponding images, and pigeonhole
differences to make them small at infinity.
-/
lemma pack_test {d : ℕ} (hd : 0 < d)
    (f : (Fin d → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (J → ℚ_[ℓ]))
    (test : (J → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] M)
    (hi : Function.Injective (test ∘ₗ f))
    {ε : ℝ} (he : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ N, ∃ (y : Fin (scale ℓ d N) → J → ℚ)
      (z : Fin (scale ℓ d N) → J → ℚ_[ℓ]),
      (∀ i, z i ∈ f.range) ∧
      (∀ i, ‖z i‖ ≤ C * (ℓ.val : ℝ)^N) ∧
      (∀ i, Lift ℓ (z i) (y i)) ∧
      (∀ i, ‖y i‖ ≤ ε) ∧
      Function.Injective (fun i => test (algebraMap ℚ _ ∘ y i)) := by
  obtain ⟨b,hb⟩ := small_set J he
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt b ℓ.2.one_lt
  obtain ⟨C,hC,H⟩ := threshold f test hi
  obtain ⟨t,ht⟩ := NormedField.exists_lt_norm ℚ_[ℓ] C
  have ht0 := hC.trans ht
  obtain ⟨D,hD,F⟩ := bound_loc f
  have hl : 0 < (ℓ.val : ℝ) := Nat.cast_pos.mpr ℓ.2.pos
  refine ⟨2*D*‖t‖*(ℓ.val : ℝ)^a, by positivity, fun N => ?_⟩
  obtain ⟨x,hx,hsep⟩ := points (Fin d) ℓ (a+N)
  let v i := t • x i
  choose w hw hw1 using fun i => Lift.exists_lift (f (v i))
  have hc : b * scale ℓ d N ≤ Fintype.card (Fin d → ZMod (ℓ.val ^ (a+N))) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_add, mul_pow]
    exact Nat.mul_le_mul_right _ (ha.le.trans (scale_ge hd a))
  obtain ⟨u,hu⟩ := hb _ _ hc w hw1
  let o : Fin (scale ℓ d N) := ⟨0,scale_pos ..⟩
  refine ⟨fun i => w (u i) - w (u o), fun i => f (v (u i) - v (u o)),
    fun _ => ⟨_,rfl⟩, ?_, ?_, fun i => hu i o, ?_⟩
  · intro i
    refine (F _).trans ?_
    dsimp only [v]
    rw [← smul_sub, norm_smul]
    have h := (norm_sub_le ..).trans (add_le_add (hx (u i)) (hx (u o)))
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h ht0.le) hD.le).trans ?_
    rw [pow_add]
    exact le_of_eq (by ring)
  · intro i
    dsimp only
    rw [map_sub]
    exact (hw _).sub (hw _)
  · intro i j heq
    have sub (w w' : J → ℚ) :
        test (algebraMap ℚ _ ∘ (w-w')) =
          test (algebraMap ℚ _ ∘ w) - test (algebraMap ℚ _ ∘ w') := by
      rw [← map_sub]
      exact congrArg test (funext fun _ => map_sub _ _ _)
    dsimp only at heq
    rw [sub, sub, sub_left_inj, ← sub_eq_zero, ← sub] at heq
    have h := H (v (u i) - v (u j)) _ (by rw [map_sub]; exact (hw _).sub (hw _)) heq
    dsimp only [v] at h
    rw [← smul_sub, norm_smul] at h
    apply u.injective
    apply hsep
    exact le_of_mul_le_mul_left (h.trans (ht.le.trans (mul_one _).ge)) ht0

end OAI.NumberTheory.Transcendence.MumfordTate.F
