module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Float
import OAI.NumberTheory.Langlands.Witt.Adic

/-!
# Time accuracy, tag perturbation estimates
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {G : Ground} {F : FieldOver G} {s : ℝ}

lemma teich_deep {x : unitBall F.K} (h : ‖x‖ ≤ Real.exp (-s)) :
    WittVector.teichmuller G.p x ∈ Tags.integralDepth G.p F.K s := by
  refine teichmuller_mem_bracket.mpr ?_
  have hp : (1:ℝ) < G.p := by exact_mod_cast (Fact.out : G.p.Prime).one_lt
  unfold Deep pRad
  rwa [Real.rpow_def_of_pos (zero_lt_one.trans hp), mul_neg,
    mul_div_cancel₀ _ (Real.log_pos hp).ne']

/-- Teichmüller labels close ⇒ tags agree to mixed precision. -/
lemma teich_accurate {x y : unitBall F.K} (L : ℕ)
    (h : ‖x-y‖ ≤ Real.exp ((G.p:ℝ)^L * -s)) :
    WittVector.teichmuller G.p x - WittVector.teichmuller G.p y ∈ mixed F s L := by
  let φ := iterateFrobeniusEquiv (unitBall F.K) G.p L
  obtain ⟨a,rfl⟩ := φ.surjective x
  obtain ⟨b,rfl⟩ := φ.surjective y
  have hd : ‖a-b‖ ≤ Real.exp (-s) := by
    refine le_of_pow_le_pow_left₀ (n := G.p^L) (pow_ne_zero _ (Fact.out : G.p.Prime).ne_zero) (Real.exp_pos _).le ?_
    rw [← norm_pow, ← Real.exp_nat_mul, Nat.cast_pow]
    rwa [← map_sub] at h
  let τ : unitBall F.K →* F.W := WittVector.teichmuller G.p
  change τ (a^G.p^L) - τ (b^G.p^L) ∈ _
  let c := τ a - τ (a-b)
  have dv : (G.p : F.W) ∣ c - τ b := by
    rw [p_dvd]
    unfold c
    rw [map_sub,map_sub]
    simp [τ]
  rw [map_pow, map_pow, ← sub_add_sub_cancel _ (c^G.p^L)]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · exact Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow (τ a) c _) (by
      rw [show τ a - c = τ (a-b) by exact sub_sub_cancel _ _]
      exact teich_deep hd)
  · exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow _ (Nat.le_succ _)).trans
      (dvd_sub_pow_of_dvd_sub dv L))

private lemma margin_dvd_relaxed {A : G.Alg} (u : G.Coord A) (n : ℕ+) :
    G.margin 0 u ∣ G.relaxed 0 u (some n) := by
  have hn : 1 < G.p^(0+1) * (n : ℕ) := by
    rw [pow_one]
    exact (Fact.out : G.p.Prime).one_lt.trans_le (Nat.le_mul_of_pos_right _ n.pos)
  exact dvd_pow_self _ (Nat.sub_pos_of_lt hn).ne'

private lemma power_dvd_relaxed_sq {A : G.Alg} (u : G.Coord A) (n : ℕ+) :
    u ^ (n : ℕ) ∣ G.relaxed 0 u (some n) ^ 2 := by
  change Precision.power u (some n) ∣ _
  rw [← G.relaxed_mul 0 u (some n), pow_two]
  exact mul_dvd_mul_left _ (margin_dvd_relaxed u n)

private lemma bound {x t : unitBall F.K} (ht : t ≠ 0) (n : ℕ) (b : ℝ)
    (hb : -2 * b ≤ n * -Real.log ‖t‖)
    (h : t^n ∣ x^2) : ‖x‖ ≤ Real.exp b := by
  obtain ⟨y,hy⟩ := h
  refine le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos b).le ?_
  rw [← Real.exp_nat_mul, ← norm_pow, hy, norm_mul, norm_pow]
  apply le_trans (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (unitBall.norm_le_one y))
  rw [← Real.exp_log (norm_pos_iff.mpr ht), ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast; linarith

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {t : unitBall F.K} {u : R.Coord F.ring}

def inkW (q : S.inputs F.ring) (j : S.Panel) : F.W :=
  R.p - WittVector.teichmuller R.p (core.proj R.p _ (q j))

-- Comparison to the scene tags for use in simulating layer moves.
def Sound (C : Scene S F) (s : ℝ) (L : ℕ) (q : S.inputs F.ring) : Prop :=
  ∀ j, (C.tag j).α - inkW q j ∈ mixed F s L

open Polynomial in
private lemma input_dvd {A : R.Alg} (u : R.Coord A) (T : Trait S) (j : S.Panel) :
    u ∣ T.input.app u j := by
  have h : X - Polynomial.C 0 ∣ T.q j := dvd_iff_isRoot.mpr (T.vanishes j)
  change u ∣ aeval u (T.q j)
  simpa using map_dvd (aeval u) h

private lemma lin {A : Type} [CommRing A] {t x y : A} (hx : t ∣ x) (hy : t ∣ y^2) :
    t ∣ (x + y)^2 := by
  rw [add_sq]
  exact dvd_add (dvd_add (dvd_pow hx two_ne_zero) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right hx _) _)) hy

lemma sound_shallow (hc : C.TagsNear (Scene.residual S F) s)
    (ht : t ≠ 0) (hs : s ≤ -Real.log ‖t‖ / 2)
    (hu : core.proj R.p _ u = (t : F.ring)) (T : Trait S) (N : Precision S)
    (e : S.inputs F.ring) (L : ℕ) :
    Sound C s L (T.nudge N 0 u e) := by
  intro j
  let x := T.nudge N 0 u e j
  have dx : u ∣ x^2 := by
    apply lin (input_dvd ..)
    rw [mul_pow]
    apply dvd_mul_of_dvd_left
    cases N j with
    | none => simp [Ground.relaxed]
    | some n => exact (dvd_pow_self _ n.pos.ne').trans (power_dvd_relaxed_sq u n)
  let y : unitBall F.K := core.proj R.p _ x
  have dy : t ∣ y^2 := by
    have h := map_dvd (core.proj R.p F.ring).hom dx
    rw [map_pow] at h
    change core.proj R.p _ u ∣ _ at h
    rw [hu] at h
    exact h
  have hd : ‖y‖ ≤ Real.exp (-s) := bound ht 1 _ (by push_cast; linarith) (by rwa [pow_one])
  unfold inkW
  rw [← sub_add]
  refine Submodule.mem_sup_left ?_
  have z : ((Scene.residual S F).tag j).α = R.p := by rfl
  have h := hc j
  rw [z] at h
  exact add_mem h (teich_deep hd)

private lemma input_proj (T : Trait S) (j : S.Panel) (hu : core.proj R.p _ u = (t : F.ring)) :
    core.proj R.p _ (T.input.app u j) = (T.eval t j : F.ring) := by
  refine (T.map_eval u (core.proj R.p _).hom j).trans ?_
  exact congrArg (fun v => T.eval v j) hu

private lemma dsub {A : Type} [CommRing A] (t r v x y : A)
    (dv : t ∣ r^2) :
    t ∣ (v + r*x - (v + t*y))^2 := by
  rw [show v + r*x - (v + t*y) = -(t*y) + r*x by ring]
  refine lin (dvd_neg.mpr (dvd_mul_right ..)) ?_
  rw [mul_pow]
  exact dvd_mul_of_dvd_left dv _

lemma sound_deep (ht : t ≠ 0)
    (hu : core.proj R.p _ u = (t : F.ring)) (T : Trait S) (N : Precision S)
    (e : S.Panel → unitBall F.K) (L : ℕ)
    (hc : C.At (T.offset N t e))
    (hd : ∀ j (n : ℕ+), N j = some n →
      -2 * ((R.p:ℝ)^L * -s) < (n : ℕ) * -Real.log ‖t‖)
    (e' : S.inputs F.ring) :
    Sound C s L (T.nudge N 0 u e') := by
  intro j
  let x : unitBall F.K := core.proj R.p _ (T.nudge N 0 u e' j)
  let y := T.offset N t e j
  unfold inkW
  rw [hc j, sub_sub_sub_cancel_left]
  refine teich_accurate L (x := x) (y := y) ?_
  let φ : R.Coord F.ring →+* unitBall F.K := (core.proj R.p _).hom.toRingHom
  have hx : x = T.eval t j + φ (R.relaxed 0 u (N j)) * φ (e' j) := by
    change φ (T.input.app u j + _) = _
    rw [map_add,map_mul]
    exact congrArg (· + _) (show φ _ = T.eval t j from input_proj T j hu)
  rw [hx]
  unfold y Trait.offset
  cases hj : N j with
  | none =>
    simp only [Ground.relaxed, Precision.power, map_zero, zero_mul, sub_self, norm_zero]
    exact (Real.exp_pos _).le
  | some n =>
    refine bound ht n _ (hd j n hj).le (dsub _ _ _ _ _ ?_)
    simpa only [map_pow,show φ u = t from hu] using map_dvd φ (power_dvd_relaxed_sq u n)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
