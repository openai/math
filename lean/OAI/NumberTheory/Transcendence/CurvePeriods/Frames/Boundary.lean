module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Coords
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Følner spaces adapted to a point (paper 6 frames)

Given an ideal vanishing at the point, we isolate a single component
through the point, by multiplying by an auxiliary polynomial. This
gives a copy of that component's coordinate ring in the original
coordinate ring (as submodule; works even in presence of nilpotents).
Indeed we use the theorem that a minimal prime is an associated prime.

Within this copy, we can apply Krull intersection for separation; we
also find a piece of the degree filtration stable up to small relative
error under multiplication by any bounded-degree polynomial. Together
this will supply a triangular multiplier space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open MvPolynomial Submodule Module

/-- Isolate a component, giving a separated filtration by order at our point. -/
private lemma exists_component_flag {R : Type*} [CommRing R] [IsNoetherianRing R]
    {J m : Ideal R} [hm : m.IsPrime] (h : J ≤ m) :
    ∃ (t : R) (G : ℕ → Ideal R), colon J {t} ≠ ⊤ ∧
      Antitone G ∧ G 0 = ⊤ ∧ ⨅ i, G i = colon J {t} ∧
      ∀ i, ∀ x ∈ G i, ∀ y ∈ m, x * y ∈ G (i + 1) := by
  obtain ⟨p,hp,hpm⟩ := Ideal.exists_minimalPrimes_le h
  have prime := hp.isPrime
  obtain ⟨t,ht⟩ := exists_eq_colon_of_mem_minimalPrimes (x := 1) (N := J) (I := p) (by
    simpa [show colon J {1} = J by ext; simp [mem_colon_singleton]] using hp)
  let π := Ideal.Quotient.mk p
  have ker : Ideal.comap π ⊥ = p := Ideal.mk_ker
  have m' : m.map π ≠ ⊤ := fun e => hm.ne_top (by
    rw [← sup_eq_left.mpr hpm, ← ker, ← Ideal.comap_map_of_surjective π
      Ideal.Quotient.mk_surjective, e]
    rfl)
  refine ⟨t, fun i => Ideal.comap π (m.map π ^ i), ht ▸ prime.ne_top, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ e => Ideal.comap_mono (Ideal.pow_le_pow_right e)
  · simp
  · rw [← Ideal.comap_iInf, Ideal.iInf_pow_eq_bot_of_isDomain _ m', ker, ht]
  · intro i x hx y hy
    rw [Ideal.mem_comap, map_mul, pow_succ]
    exact Ideal.mul_mem_mul hx (Ideal.mem_map_of_mem π hy)

open Filter

/-- Find a step of slow relative growth. -/
lemma exists_slow_step {g : ℕ → ℝ} (pos : ∀ n, 0 < g n)
    {d : ℕ} (bound : ∀ n, g n ≤ ((n : ℝ) + 1) ^ d)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (b : ℕ) :
    ∃ n, C * (g (n + b) - g n) < δ * g (n + b) := by
  by_contra! fast
  let r := 1 + δ / (C+1)
  have hr : 1 < r := (lt_add_iff_pos_right _).mpr (by positivity)
  have hr0 : 0 < r := one_pos.trans hr
  have step (n) : r * g n ≤ g (n + b) := by
    have hp := mul_pos hδ (pos (n+b))
    have mono : 0 ≤ g (n+b) - g n := by
      by_contra! h
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hC h.le)
        (hp.trans_le (fast n))
    dsimp only [r]
    rw [add_mul, one_mul, ← le_sub_iff_add_le', div_mul_eq_mul_div,
      div_le_iff₀' (by positivity)]
    exact ((mul_le_mul_of_nonneg_left (sub_nonneg.mp mono) hδ.le).trans (fast n)).trans
      (mul_le_mul_of_nonneg_right (by simp) mono)
  have lower (n : ℕ) : r ^ n * g 0 ≤ g (n*b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_left ih hr0.le).trans (step _)
  have t := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul (((b:ℝ)+1)^d)
  rw [mul_zero] at t
  obtain ⟨n,hn,hn'⟩ :=
    ((t.eventually (gt_mem_nhds (pos 0))).and (eventually_ge_atTop 1)).exists
  apply hn.not_ge
  rw [← mul_div_assoc, ← mul_pow, le_div_iff₀' (pow_pos hr0 _)]
  refine ((lower n).trans (bound _)).trans (pow_le_pow_left₀ (by positivity) ?_ d)
  rw [Nat.cast_mul, mul_comm (_+1), mul_add, mul_one]
  exact add_le_add le_rfl (by exact_mod_cast hn')

variable {σ K : Type} [Field K]

/-- Bounded-degree piece. -/
abbrev piece (σ K : Type) [Field K] (n : ℕ) :=
  restrictTotalDegree σ K n

lemma mem_piece {n : ℕ} {p : MvPolynomial σ K} :
    p ∈ piece σ K n ↔ p.totalDegree ≤ n :=
  mem_restrictTotalDegree ..

lemma piece_mono : Monotone (piece σ K) :=
  fun _ _ h _ hp => mem_piece.mpr ((mem_piece.mp hp).trans h)

variable [Finite σ]

open PolyAction in
private lemma small_boundary {I : Submodule K (MvPolynomial σ K)} (hi : 1 ∉ I)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (b : ℕ) :
    ∃ n,
      let W := piece σ K n
      let V := piece σ K (n+b)
      C * (finrank K V - (finrank K ↥((V ⊓ I) ⊔ W) : ℝ)) <
        δ * (finrank K V - (finrank K ↥(V ⊓ I) : ℝ)) := by
  let g (n : ℕ) : ℝ := finrank K (piece σ K n) - (finrank K ↥(piece σ K n ⊓ I) : ℝ)
  have pos n : 0 < g n := by
    refine sub_pos.mpr (Nat.cast_lt.mpr (finrank_lt_finrank_of_lt
      (lt_of_le_not_ge inf_le_left ?_)))
    exact fun h => hi ((h (show 1 ∈ piece σ K n by simp [mem_piece])).2)
  let := Fintype.ofFinite σ
  have bound n : g n ≤ ((n : ℝ) + 1) ^ Fintype.card σ := by
    refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
    norm_cast
    have h : Function.Injective ⇑(coeffVec n ∘ₗ (piece σ K n).subtype) :=
      fun p q e => Subtype.ext
        (coeffVec_ext (mem_piece.mp p.property) (mem_piece.mp q.property) e)
    exact (LinearMap.finrank_le_finrank_of_injective h).trans
      ((finrank_fintype_fun_eq_card K).le.trans (Mon.card_le σ n))
  obtain ⟨n,hn⟩ := exists_slow_step pos bound hC hδ b
  refine ⟨n, ?_⟩
  intro W V
  have sub : W ≤ V := piece_mono (Nat.le_add_right _ _)
  have := finiteDimensional_of_le (show V ⊓ I ≤ V from inf_le_left)
  have hr := congrArg (Nat.cast : ℕ → ℝ) (finrank_sup_add_finrank_inf_eq (V ⊓ I) W)
  rw [inf_right_comm, inf_eq_right.mpr sub, Nat.cast_add, Nat.cast_add] at hr
  rw [show (finrank K V - (finrank K ↥((V ⊓ I) ⊔ W) : ℝ)) = g (n+b) - g n by
    dsimp only [g]; linarith only [hr]]
  exact hn

/-- Supply all the data needed for triangularization after multiplying
by the auxiliary `t`. Then the relevant kernel is the colon `(J:t)`;
`W ≤ V` is the good range; `F` is a filtration. -/
lemma boundary_data (b : ℕ) (x : σ → K)
    (J : Ideal (MvPolynomial σ K)) (h : J ≤ RingHom.ker (eval x))
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ (t : MvPolynomial σ K) (n : ℕ) (F : ℕ → Submodule K (MvPolynomial σ K)) (N : ℕ),
      let W := piece σ K n
      let V := piece σ K (n+b)
      let T := V ⊓ (colon J {t}).restrictScalars K
      Antitone F ∧ F 0 = V ∧ F N = T ∧
      (∀ i, ∀ p ∈ F i, p ∈ W → ∀ q ∈ piece σ K b, eval x q = 0 →
        p * q ∈ F (i+1)) ∧
      C * (finrank K V - (finrank K ↥(T ⊔ W) : ℝ)) <
        δ * (finrank K V - (finrank K T : ℝ)) := by
  have := RingHom.ker_isPrime (eval x)
  obtain ⟨t,G,ne,anti,start,last,mul⟩ := exists_component_flag h
  obtain ⟨n,hn⟩ := small_boundary (I := (colon J {t}).restrictScalars K)
    (fun e => ne ((Ideal.eq_top_iff_one _).mpr e)) hC hδ b
  let V := piece σ K (n+b)
  let F (i : ℕ) := V ⊓ (G i).restrictScalars K
  have anti' : Antitone F := fun _ _ le => inf_le_inf le_rfl (anti le)
  obtain ⟨N,_,min⟩ := (measure fun i => finrank K (F i)).wf.has_min _ Set.univ_nonempty
  have := finiteDimensional_of_le (show F N ≤ V from inf_le_left)
  have bottom (i) : F N ≤ F i := by
    rcases le_total i N with a|a
    · exact anti' a
    · by_contra hnle
      exact min i trivial (finrank_lt_finrank_of_lt (lt_of_le_not_ge (anti' a) hnle))
  refine ⟨t,n,F,N,anti',?_,?_,?_,hn⟩
  · simp [F,start,V]
  · rw [← last]
    refine le_antisymm ?_ (inf_le_inf le_rfl (iInf_le G N))
    intro p hp
    exact ⟨hp.1, Ideal.mem_iInf.mpr fun i => (bottom i hp).2⟩
  · intro i p hp hpw q hq e
    exact ⟨mem_piece.mpr ((totalDegree_mul p q).trans
      (Nat.add_le_add (mem_piece.mp hpw) (mem_piece.mp hq))), mul i p hp.2 q e⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Frames
