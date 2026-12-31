module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.Stock
import OAI.ArithmeticGeometry.Langlands.FF.B.WittMaps

/-!
# Integral periods from a Stock
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Adic Matrix

variable [Theory] (P : Spread) (S : Sheet P.E (AbsGal P.F) P.d)
variable [NormedAlgebra ℚ_[P.p] S.K]

variable {P S} [WittData]
variable {h : ℕ}

/-- Letterwise link. -/
private def Tie (h : ℕ) (X : BoxMat P.d (Paint P.p S)) (U : M P S) : Prop :=
  ∀ i j, Link h (X i j) (U i j)

namespace Tie

variable {X Y : BoxMat P.d (Paint P.p S)} {U V : M P S}

lemma mul (hx : Tie h X U) (hy : Tie h Y V) : Tie h (X * Y) (U * V) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Link.sum fun k _ => (hx i k).mul (hy k j)

lemma smul {a : Paint P.p S} {b : R P S}
    (ha : Link h a b) (hx : Tie h X U) : Tie h (a • X) (b • U) :=
  fun i j => ha.mul (hx i j)

lemma sum {ι : Type} {t : Finset ι} {f : ι → BoxMat P.d (Paint P.p S)} {g : ι → M P S}
    (hf : ∀ i, Tie (S := S) h (f i) (g i)) :
    Tie h (∑ i ∈ t, f i) (∑ i ∈ t, g i) := fun j k => by
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact Link.sum fun i _ => hf i j k

lemma coeff (x : BoxMat P.d S.O) :
    Tie h ((Paint.ofO P.p S).mapMatrix x) (io P S x) :=
  fun _ _ => Link.stain _

lemma one : Tie (S := S) h 1 1 := by simpa only [map_one] using coeff (h := h) (S := S) 1

lemma proj' :
    Tie (S := S) h (proj S.co) (io P S (proj S.co)) := by
  have e : (Paint.ofO P.p S).mapMatrix (proj S.co) = proj S.co := by
    ext i j
    simp [RingHom.mapMatrix_apply, Period.proj, diagonal_apply, apply_ite (Paint.ofO P.p S)]
  rw [← e]
  exact coeff _

lemma trans (hx : Tie h X U) (hu : Dim (rad h) (U - V) (precision h)) : Tie h X V :=
  fun i j => (hx i j).trans (hu i j)

lemma motion (hx : Tie h X U) (y : C P →+* C P) (hy : ∀ x, ‖y x‖ = ‖x‖) :
    Tie h ((Paint.map S (WittVector.map (unitBall.map y fun x => (hy x).le))).mapMatrix X)
      (act P S (B.map _ _ y fun x => (hy x).le) U) :=
  fun i j => (hx i j).map _ _ (fun b => B.map_ofWitt b)
    fun _ _ hd => hd.map (rad_mem _) _ _

lemma frob (hx : Tie h X U) (n : ℕ) :
    Tie h ((Paint.map S (Witt.frob ^ n).toRingHom).mapMatrix X)
      (act P S (sigma P n) U) := by
  intro i j
  refine (hx i j).map _ _ ?_ ?_
  · intro b
    rw [sigma, tunnel, B.phi_ofWitt, zpow_natCast]
    rfl
  · intro x d hd
    rw [sigma, High, B.gauss_phi (rad_mem _), zpow_natCast]
    have hp : (1 : ℝ) ≤ P.p := by exact_mod_cast (Fact.out : P.p.Prime).one_lt.le
    have hs := zero_lt_one.trans_le (rad_one h)
    exact rise hd hs (le_mul_of_one_le_right hs.le (one_le_pow₀ hp))

lemma edge (hx : Tie h X U) (hy : Tie h Y U)
    (e : Paint.away.mapMatrix X = Paint.away.mapMatrix Y) :
    Paint.Edge h X Y := by
  intro i j
  obtain ⟨y, he, hd⟩ := (hx i j).sub (hy i j)
  rw [sub_self, sub_zero] at hd
  refine ink_detect (by rw [map_sub, sub_eq_zero]; exact congrFun (congrFun e i) j) he hd

lemma exists_tie (hu : Dim 1 U 1) (h : ℕ) :
    ∃ X, Tie h X U ∧ Paint.away.mapMatrix X = 0 := by
  choose x hx hy using fun i j => Link.exists_link (S := S) (hu i j) h
  exact ⟨Matrix.of x, hx, Matrix.ext hy⟩

end Tie

omit [Theory] [WittData] [NormedAlgebra ℚ_[P.p] S.K] in
lemma away_map (f : AinfC P.p →+* AinfC P.p) (x : BoxMat P.d (Paint P.p S)) :
    Paint.away.mapMatrix ((Paint.map S f).mapMatrix x) = Paint.away.mapMatrix x :=
  Matrix.ext fun _ _ => Paint.away_map ..

omit [Theory] [WittData] [NormedAlgebra ℚ_[P.p] S.K] in
lemma away_smul (a : Paint P.p S) (x : BoxMat P.d (Paint P.p S)) :
    Paint.away.mapMatrix (a • x) = Paint.away a • Paint.away.mapMatrix x :=
  Matrix.ext fun i j => map_mul Paint.away a (x i j)

namespace Stock
variable {z : C P} (s : Stock P S z)

structure Rep (h : ℕ) (W : WPeriod P S) : Prop where
  U : Tie h W.U s.U
  V : Tie h W.V s.V
  aw : Paint.away.mapMatrix W.U = 0
  delta : Draft h s.delta W.delta
  c (k : ℕ) (hk : k ≠ 0) : Draft h (s.c k) (W.c k)

lemma rep (h : ℕ) : ∃ W, s.Rep h W := by
  obtain ⟨U, u, a⟩ := Tie.exists_tie s.dim_u h
  obtain ⟨V, v,-⟩ := Tie.exists_tie s.dv h
  obtain ⟨d, hd⟩ := exists_draft s.dd h
  have : ∀ k, ∃ c, k ≠ 0 → Draft h (s.c k) c := by
    intro k
    by_cases hk : k = 0
    · exact ⟨0, fun g => (g hk).elim⟩
    · obtain ⟨c, hc⟩ := exists_draft (s.dc k hk) h
      exact ⟨c, fun _ => hc⟩
  choose c hc using this
  exact ⟨⟨U, V, d, c⟩, u, v, a, hd, hc⟩

include s in
public theorem periods [AxTransport] (hz : z ≠ 0)
    (hf : ∀ i, P.base.galMap i • z.sharp = z.sharp) :
    ∃ K : ℕ, 0 < K ∧ ∀ h : ℕ, ∃ W : WPeriod P S, W.Valid z K h := by
  obtain ⟨m, hm⟩ := s.moves hz hf
  obtain ⟨a, ha⟩ := s.td.low
  obtain ⟨b, hb⟩ := s.tc.low
  refine ⟨m + a + b + 1, by omega, fun h => ?_⟩
  obtain ⟨W, w⟩ := s.rep h
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · apply (w.U.mul w.V).edge
    · rw [s.right]
      exact Tie.smul (Link.scalar w.delta) Tie.one
    · rw [map_mul, w.aw, zero_mul, away_smul, Paint.away_scalar, zero_smul]
  · apply (w.V.mul w.U).edge
    · rw [s.left]
      exact Tie.smul (Link.scalar w.delta) Tie.one
    · rw [map_mul, w.aw, mul_zero, away_smul, Paint.away_scalar, zero_smul]
  · intro r hr
    exact ⟨ha _ (by omega) h _ w.delta r hr, hb _ (by omega) h _ (w.c _ one_ne_zero) r hr⟩
  · intro j
    apply (Tie.proj'.mul (w.U.frob _)).edge
    · rw [s.phi, ← mul_assoc, ← map_mul]
      exact (Tie.coeff _).mul w.U
    · rw [map_mul, away_map, map_mul, w.aw, mul_zero, mul_zero]
  · intro y hy i hcl u hu l hl
    apply (w.U.mul (Tie.coeff _)).edge
    · rw [s.galois i l hl]
      refine Tie.sum (fun k => Tie.smul ((Link.kum hu).pow _) ?_)
      rw [WPeriod.block]
      refine Tie.smul ?_ (Tie.mul ?_ ?_)
      · split_ifs with hk
        · rw [hk, s.c0, map_one]
          exact Link.one
        · exact Link.scalar (w.c _ hk)
      · rw [← map_pow, ← map_pow]
        exact Tie.coeff _
      · exact (w.U.motion y hy).trans (hm _ (by omega) h y hy _ hcl)
    · rw [map_mul, w.aw, zero_mul, map_sum]
      refine (Finset.sum_eq_zero fun _ _ => ?_).symm
      rw [away_smul, WPeriod.block, away_smul, map_mul, away_map, w.aw,
        mul_zero, smul_zero, smul_zero]

end Stock
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal
