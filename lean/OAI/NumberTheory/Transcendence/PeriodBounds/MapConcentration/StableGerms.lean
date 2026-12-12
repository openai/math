module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.ExponentialBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Rescaling

/-!
# Germ engineering

Building a rational map with prescribed behavior on many small disks.
We work at two scales: inside a 'zoom' taking x to a + r x, and
thereinside inside any of many 'shifts', each taking x to z + τ x.

Two ingredients are assumed:
* Constants can be approximated extremely well (in zoom).
* There are stably interpolable exists_interpolable_rows (in zoom).
Both are allowed arbitrary normalizing scalars, as long as
common to all instances (all constants; all exists_interpolable_rows).

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open scoped MvPolynomialNorm
open MvPolynomial

open Budget

variable {ι E : Type} [NormedField E]

@[expose] public section

variable (B : Budget) (a : ι → E) (r : E) (d : ℕ)

structure Stable : Prop where
  scalars : B.Scalars E
  center : ∀ i, B.OK 1 (a i)
  low : B (-1) ≤ ‖r‖
  high : ‖r‖ ≤ 1
  pos : 0 < d
  size : (↑(6 * d) : ℝ) ≤ B 1

/-- Approximation to constants, up to common normalization. -/
def ApproximatesConstantsAt (θ : E) : Prop :=
  ∀ c : E, B.OK 120 c → ∃ f : MvPolynomial ι ℤ, f.totalDegree ≤ d ∧
    B.OK 1000 f ∧ B.OK (-130) (C θ * zoom a r f - C c)

def Tint : Prop := ∃ θ, ApproximatesConstantsAt B a r d θ

/-- A family of stably interpolable exists_interpolable_rows. -/
def Fleet (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  (Fintype.card I : ℝ) ≤ B 1 ∧
    ∃ (z : I → ι → E), (∀ l i, ‖z l i‖ ≤ 1/2) ∧
    ∃ (χ : E) (g : I → MvPolynomial ι ℤ) (c : I → I → E),
      let v := fun i => C χ * zoom a r (g i)
      (∀ i, (g i).totalDegree ≤ d) ∧ (∀ i, B.OK 3 (g i)) ∧
      (∀ i, B.OK 1 (v i)) ∧ (∀ k i, B.OK 6 (c k i)) ∧
      ∀ k l, ∑ i, c k i * eval (z l) (v i) = if k = l then 1 else 0

def target (ε : E) (i : Option ι) : MvPolynomial ι E :=
  i.elim (C ε) X

/-- A many-germ map:
* centers z and scalar τ describing shifts;
* separators;
* the arithmetic polynomials realizing target data. -/
def Orchard (I : Type) [DecidableEq I] : Prop :=
  ∃ (z : I → ι → E) (τ : E), (∀ j i, ‖z j i‖ + ‖τ‖ ≤ 1) ∧
    (∀ k, ∃ p : MvPolynomial ι E, ∀ l,
      B.OK (-80) (shift (z l) τ p - (if k = l then 1 else 0))) ∧
    ∃ ε : E, B (-6) ≤ ‖ε‖ ∧ B.OK (-5) ε ∧
    ∃ (μ : E) (f : Option ι → MvPolynomial ι ℤ),
      (∀ i, (f i).totalDegree ≤ 6 * d) ∧ (∀ i, B.OK 5000 (f i)) ∧
      ∀ i j, B.OK (-40) (shift (z j) τ (C μ * zoom a r (f i)) - target ε i)

theorem target_ok {ε : E} (h : B.OK (-5) ε) (i : Option ι) :
    B.OK 0 (target ε i) := by
  cases i with
  | none => exact h.C.mono (by decide)
  | some j => exact .X j

end

variable {B : Budget} {a : ι → E} {r θ τ : E} {d : ℕ}
  {I : Type} [Fintype I] [DecidableEq I]

private theorem exists_approximate_delta (s : Stable B a r d) (ht : ApproximatesConstantsAt B a r d θ) (hτ : B.OK (-100) τ)
    (fleet : Fleet B a r d I) :
    ∃ (z : I → ι → E), (∀ l i, ‖z l i‖ + ‖τ‖ ≤ 1) ∧ ∃ σ : E,
      ∀ k, ∃ p : MvPolynomial ι ℤ,
        p.totalDegree ≤ 2 * d ∧ B.OK 1010 p ∧ ∀ l,
        B.OK (-80) (shift (z l) τ (C σ * zoom a r p) - (if k = l then 1 else 0)) := by
  obtain ⟨hc, z, hz, χ, g, c, data⟩ := fleet
  have h l i : ‖z l i‖ + ‖τ‖ ≤ 1 :=
    (add_le_add (hz l i) (hτ.le.trans ((B.mono (by decide)).trans B.half))).trans (by norm_num)
  refine ⟨z, h, θ * χ, fun k => ?_⟩
  let v i := C χ * zoom a r (g i)
  obtain ⟨gd, gh, vh, ch, e⟩ := data
  choose f fd fh he using fun i => ht (c k i) ((ch k i).mono (by decide))
  let p := ∑ i, f i * g i
  refine ⟨p, ?_, ?_, fun l => ?_⟩
  · rw [two_mul]
    exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans (add_le_add (fd i) (gd i))
  · exact (OK.sum _ hc (fun i => (fh i).mul (gh i))).mono (by decide)
  -- Ideal interpolation in zoom.
  let q := ∑ i, C (c k i) * v i
  have value : eval (z l) q = if k = l then 1 else 0 := by
    simpa only [q, v, map_sum, map_mul, eval_C] using e k l
  have qd : q.totalDegree ≤ 6 * d := totalDegree_finsetSum_le fun i _ =>
    (deg_C_mul ..).trans ((deg_C_mul ..).trans ((deg_zoom ..).trans
      ((gd i).trans (by omega))))
  have qh : B.OK 8 q := OK.sum _ hc fun i => (ch k i).C.mul (vh i)
  have err : B.OK (-128) (C (θ * χ) * zoom a r p - q) := by
    unfold p q
    rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine OK.sum (F := MvPolynomial ι E) (-129) hc fun i => ?_
    rw [map_mul, map_mul, mul_mul_mul_comm]
    change B.OK _ (_ * v i - _)
    rw [← sub_mul]
    exact (he i).mul (vh i)
  -- Shift to l.
  have spec : B.OK (8 + 1 - 100) (shift (z l) τ q - C (eval (z l) q)) := by
    rw [sub_eq_add_neg, OK, B.add, B.add]
    exact (norm_shift_tiny (h l) qd).trans
      (mul_le_mul (mul_le_mul qh.le s.size (by positivity) (B.pos _).le)
        hτ.le (norm_nonneg _) (mul_nonneg (B.pos _).le (B.pos _).le))
  rw [value, apply_ite (C (σ := ι)), map_one, map_zero] at spec
  rw [← sub_add_sub_cancel _ (shift (z l) τ q), ← map_sub]
  exact ((err.of (norm_shift (h l) _)).add spec).mono (by decide)

private theorem aim (s : Stable B a r d) (ht : ApproximatesConstantsAt B a r d θ)
    (hl : B (-101) ≤ ‖τ‖)
    (z : ι → E) (h : ∀ i, ‖z i‖ + ‖τ‖ ≤ 1) {ε : E} (hε : B.OK (-5) ε)
    (j : Option ι) :
    ∃ q : MvPolynomial ι ℤ, q.totalDegree ≤ 2 * d ∧ B.OK 1010 q ∧
      B.OK 110 (C θ * zoom a r q) ∧
      B.OK (-100) (shift z τ (C θ * zoom a r q) - target ε j) := by
  cases j with
  | none =>
    obtain ⟨q, qd, qh, qe⟩ := ht ε (hε.mono (by decide))
    refine ⟨q, qd.trans (by omega), qh.mono (by decide), ?_, ?_⟩
    · rw [← sub_add_cancel (C θ * zoom a r q) (C ε)]
      exact (qe.add hε.C).mono (by decide)
    · change B.OK _ (_ - C ε)
      rw [← shift_C z τ ε, ← map_sub]
      exact (qe.of (norm_shift h _)).mono (by decide)
  | some i =>
    -- Lift the affine coordinate whose shifted version is X i.
    let u := r⁻¹ * τ⁻¹
    let v := u * (a i + r * z i)
    have hr : B.OK 0 r := .unit s.high
    have hz : B.OK 0 (z i) :=
      .unit ((le_add_of_nonneg_right (norm_nonneg _)).trans (h i))
    have hu : B.OK 102 u := (OK.inv s.low).mul (OK.inv hl)
    have hv : B.OK 104 v := hu.mul ((s.center i).add (hr.mul hz))
    let x := zoom a r (X i)
    let L := C u * x - C v
    have hx : B.OK 2 x := by
      unfold x
      rw [zoom_X]
      exact (s.center i).C.add (hr.C.mul (.X i))
    have hL : B.OK 105 L := (hu.C.mul hx).sub hv.C
    have e : shift z τ L = target ε (.some i) := by
      have nr := norm_pos_iff.mp ((B.pos _).trans_le s.low)
      have nt := norm_pos_iff.mp ((B.pos _).trans_le hl)
      have cancel : C u * (C r * C τ) = (1 : MvPolynomial ι E) := by
        have : u * (r * τ) = 1 := by unfold u; field_simp
        rw [← map_mul, ← map_mul, this, map_one]
      change _ = X i
      simp only [L, x, zoom_X, map_sub, map_mul, map_add, shift_C, shift_X, v]
      linear_combination X i * cancel

    obtain ⟨f, fd, fh, fe⟩ := ht u (hu.mono (by decide))
    obtain ⟨g, gd, gh, ge⟩ := ht v (hv.mono (by decide))
    let q := f * X i - g
    have qe : B.OK (-127) (C θ * zoom a r q - L) := by
      unfold q L
      rw [map_sub, map_mul, mul_sub, ← mul_assoc, sub_sub_sub_comm, ← sub_mul]
      exact (fe.mul hx).sub ge
    refine ⟨q, ?_, ((fh.mul (.X i)).sub gh).mono (by decide), ?_, ?_⟩
    · rw [two_mul]
      refine (totalDegree_sub ..).trans
        (max_le ((totalDegree_mul ..).trans (add_le_add fd ?_)) (gd.trans (by omega)))
      rw [totalDegree_X]
      exact s.pos
    · rw [← sub_add_cancel (C θ * zoom a r q) L]
      exact (qe.add hL).mono (by decide)
    · rw [← e, ← map_sub]
      exact (qe.of (norm_shift h _)).mono (by decide)

/-- Gluing by squared multipliers: at pixel j the j-th summand gives
the target up to small error. Each other pixel's data is allowed to be
large here, but its multiplier is tiny and enters to order 2. -/
private theorem squares {R : Type} [SeminormedCommRing R] [NormOneClass R]
    (hc : (Fintype.card I : ℝ) ≤ B 1) {t : R} (ht : B.OK 0 t)
    (j : I) (p q : I → R)
    (hp : ∀ i, B.OK (-80) (p i - (if i = j then 1 else 0)))
    (hq : ∀ i, B.OK 110 (q i))
    (he : B.OK (-100) (q j - t)) :
    B.OK (-40) ((∑ i, p i ^ 2 * q i) - t) := by
  rw [show t = ∑ i, if i = j then t else 0 by simp, ← Finset.sum_sub_distrib]
  refine OK.sum (F := R) (-41) hc fun i => ?_
  specialize hp i
  by_cases e : i = j
  · subst i
    rw [ite_eq_left rfl] at hp ⊢
    have h : B.OK 1 (p j) := by
      rw [← sub_add_cancel (p j) 1]
      exact hp.add .one
    have k : B.OK 1 (q j) := by
      rw [← sub_add_cancel (q j) t]
      exact he.add ht
    rw [show p j ^ 2 * q j - t =
      (p j - 1) * (p j + 1) * q j + (q j - t) by ring]
    exact (((hp.mul (h.add .one)).mul k).add he).mono (by decide)
  · rw [ite_eq_right e, sub_zero] at hp ⊢
    rw [sq]
    exact ((hp.mul hp).mul (hq i)).mono (by decide)

public theorem graft (s : Stable B a r d)
    (tint : Tint B a r d) (fleet : Fleet B a r d I) :
    Orchard B a r d I := by
  obtain ⟨θ, ht⟩ := tint
  obtain ⟨τ, -, hl, hu⟩ := s.scalars (-100)
  obtain ⟨z, hz, σ, light⟩ := exists_approximate_delta s ht hu fleet
  choose p pd ph pe using light
  obtain ⟨ε, -, hlo, hε⟩ := s.scalars (-5)
  refine ⟨z, τ, hz, fun k => ⟨_, pe k⟩, ε, hlo, hε, ?_⟩
  choose q qd qh qz qe using (fun i j => aim s ht hl (z j) (hz j) hε i)
  refine ⟨σ ^ 2 * θ, fun i => ∑ k, p k ^ 2 * q i k,
    fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · refine totalDegree_finsetSum_le fun k _ => ?_
    rw [sq, show 6 * d = 2 * d + 2 * d + 2 * d by omega]
    exact (totalDegree_mul ..).trans
      (add_le_add ((totalDegree_mul ..).trans (add_le_add (pd k) (pd k))) (qd i k))
  · simp only [sq]
    exact (OK.sum _ fleet.1 (fun k => ((ph k).mul (ph k)).mul (qh i k))).mono (by decide)
  · have split :
        C (σ ^ 2 * θ) * zoom a r (∑ k, p k ^ 2 * q i k) =
        ∑ k, (C σ * zoom a r (p k)) ^ 2 * (C θ * zoom a r (q i k)) := by
      rw [map_sum, Finset.mul_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, mul_pow, mul_mul_mul_comm]
    dsimp only
    rw [split, map_sum]
    simp_rw [map_mul (shift _ _) (_ ^ 2), map_pow]
    exact squares fleet.1 (target_ok B hε i) j _ _ (fun k => pe k j)
      (fun k => (qz i k).of (norm_shift (hz j) _)) (qe i j)

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
