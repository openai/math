module

public import OAI.NumberTheory.RankCircuits.PF.Digits
public import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-! Bounded-kernel exchange. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis

theorem mask_pow [Fintype S] [Fintype X] {L : Layout S X} {m : X → K} (hm : L.Pure m) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℕ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, Box (L.pow n) (mask i)) ∧
      (∀ i z, mask i z ≠ 0 → c i = tpow m n z) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  have hpow (z) : tpow m n z = r ^ n * ∏ s, g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_comm]
  -- Mask out each possible tuple `g z`. These are determined by histograms
  -- (as in Tensor/Dual/Symmetric).
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℕ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, ?_⟩
  · choose p hp using (fun i : B => i.property)
    have inj : Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow, Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit]
  · refine ⟨?_, fun z => by unfold mask; split <;> simp⟩
    let gate (s : S) (z) : ℕ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
    · intro s x y e
      have hxy : g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate, hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate, hit]
      · next hne =>
        have hneq : ¬ ∀ s, i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s, hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)).symm

  · intro i z h
    have : i = hit z := by simpa [mask] using h
    subst i
    exact (hpow z).symm

namespace Session

variable (s : Session P K) [Fintype X] [Fintype Y] [Fintype Z]

lemma mult_bound {f : Y → K} (h : ColumnBound s.v s.na 1 f)
    {p : Y → ℕ} (hp : ∀ y, p y ≤ 1)
    {z : K} (hz : ∀ y, p y ≠ 0 → z = f y)
    {d : ℕ} (hd : d ≤ ∑ y, p y) : s.v (d • z) ≤ 1 := by
  rw [nsmul_eq_mul, map_mul]
  unfold ColumnBound at h
  split at h
  · next ha =>
      by_cases h0 : ∀ y, p y = 0
      · have : d = 0 := by simpa [h0] using hd
        simp [this]
      push Not at h0
      obtain ⟨y,hy⟩ := h0
      rw [hz y hy]
      cash [s.nat ha d, h y, s.v.nonneg (f y)]
  · rw [s.arch (by simp_all only [Bool.not_eq_true])]
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (s.v.nonneg z)) ?_
    rw [Nat.cast_sum, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (fun y _ => ?_)) h
    by_cases h : p y = 0
    · cash [s.v.nonneg (f y)]
    rw [hz y h]
    cash [hp y, s.v.nonneg (f y)]

variable [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
  {L : Layout S X} {N : Layout S Y}


lemma q_mask {T : Z × X → K} {U : Z × Y → K} (ht : T ≠ 0) (hu : U ≠ 0)
    {f : X × Y → K} (h : ∀ x, ColumnBound s.v s.na 1 (fun y => f (x,y)))
    (hu' : ∀ z y, U (z,y) = ∑ x, T (z,x) * f (x,y))
    {I : Type} [Fintype I] (c : I → K) (m : I → X × Y → ℕ)
    (he : ∀ a, f a = ∑ i, c i * m i a)
    (hm : ∀ i, Box (L.prod N) (m i))
    (hc : ∀ i a, m i a ≠ 0 → c i = f a)
    {n e d : ℕ} (hd : Fintype.card I ≤ (n+1)^d)
    (ha : Fintype.card Y ≤ 2^(e*n))
    (R : Layout S Z) :
    s.q (R.prod N) U ≤ s.q (R.prod L) T +
      P.spread * (d + e * Fintype.card S : ℕ) * log (n+1) := by
  refine s.upper hu ?_
  intro A M g hg χ β hχ
  let w i (a : (A × Z × X) × Y) :=
    m i (a.1.2.2, a.2) * g (a.1.1, a.1.2.1, a.2)
  have hw i : Box (((M.map P.inc).prod (R.prod L)).prod N) (w i) :=
    by
      let D := ((M.map P.inc).prod (R.prod L)).prod N
      unfold w
      exact Box.mul ((hm i).pull (M := D) (f := fun a => (a.1.2.2, a.2))
        (fun _ _ _ e => ⟨e.1.2.2,e.2⟩)) (hg.pull (M := D) (f := fun a => (a.1.1, a.1.2.1, a.2))
        (fun _ _ _ e => ⟨e.1.1,e.1.2.1,e.2⟩))
  have ha' i a : (∑ y, w i (a,y)) ≤ 2^(e*n) :=
    (Finset.sum_le_sum (fun y _ => (hw i).2 (a,y))).trans (by simpa)
  have hb i (a : A × Z × X) d' (hd' : d' ≤ ∑ y, w i (a,y)) :
      s.v (d' • c i) ≤ 1 :=
    s.mult_bound (h a.2.2) (fun y => (hw i).2 (a,y))
      (fun y h => hc i _ (left_ne_zero_of_mul h)) hd'
  have H := Market.quote_many hd
    (fun i => s.ask_many ht (hw i).1.contract hχ (ha' i) (hb i))
  refine H.adjust ?_ (by cash)
  intro a
  simp only [reply, Fintype.sum_prod_type, hu', he, Finset.mul_sum, map_sum, Finset.smul_sum,
    Finset.sum_smul, w, AddMonoidHom.comp_apply, mulL]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_comm]

  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
  congr 1
  ring

lemma q_exchange {T : X → K} {U : Y → K} (ht : T ≠ 0) (hu : U ≠ 0)
    {f : X × Y → K} (hf : (L.prod N).Pure f)
    (h : ∀ x, ColumnBound s.v s.na 1 (fun y => f (x,y)))
    (hu' : ∀ y, U y = ∑ x, T x * f (x,y))
    (n : ℕ) (R : Layout S Z) {W : Z → K} (hw : W ≠ 0) :
    s.q (R.prod (N.pow n)) (tmul W (tpow U n)) ≤
      s.q (R.prod (L.pow n)) (tmul W (tpow T n)) +
        P.spread * (Fintype.card (X × Y) + bits Y * Fintype.card S : ℕ) * log (n+1) := by
  obtain ⟨I,_,hd,c,m,he,hm,hc⟩ := mask_pow hf n

  let a (p : (Fin n → X) × (Fin n → Y)) (i : Fin n) := (p.1 i, p.2 i)
  have ha : ((L.pow n).prod (N.pow n)).Local ((L.prod N).pow n) a :=
    fun _ _ _ e i => ⟨e.1 i,e.2 i⟩
  refine s.q_mask (f := fun p => tpow f n (a p)) (tmul_ne_zero hw (tpow_ne_zero ht n))
    (tmul_ne_zero hw (tpow_ne_zero hu n)) ?_ ?_ c _ (fun p => he (a p))
    (fun i => (hm i).pull ha) (fun _ _ => hc _ _) hd ?_ R
  · intro x
    unfold ColumnBound at h ⊢
    simp only [tpow_apply,a,map_prod]
    cases hb : s.na
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [← Fintype.prod_sum (fun i y => s.v (f (x i,y)))]
      exact Finset.prod_le_one₀
        (fun _ _ => Finset.sum_nonneg (fun _ _ => s.v.nonneg _))
        (fun _ _ => h _)
    · simp only [hb, ↓reduceIte] at h ⊢
      exact fun y => Finset.prod_le_one₀ (fun _ _ => s.v.nonneg _) (fun _ _ => h _ _)
  · simp only [tmul_apply,tpow_apply,a,hu', Fintype.prod_sum, Finset.prod_mul_distrib,
      Finset.mul_sum, mul_assoc, implies_true]
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  gcongr
  exact card_le_bits Y

end Session
end OAI.NumberTheory.RankCircuits.PF
