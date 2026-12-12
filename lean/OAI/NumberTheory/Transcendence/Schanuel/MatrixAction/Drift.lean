module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Basic

/-!
# Matched drift with classical control

Suppose the labels X of x can control a classical bit by p(X) when matched
to temperature t. Then on a quantum ghost at t the conditional permutation
"if p, swap" likewise fixes the state: commute the cold flip with
the controlled ghost swap controlled by the classical bit.

Consider a wave depending on p, changing sign under the swap (e.g. paired
frequencies ±w). It has exact matched drift. Here is a CAT proof, without a
holomorphic strip: all exponents of waves with exact drift form an additive
subgroup. Indeed drift is always an asymptotic slope lower bound, and squared
distance satisfies quadrilateral inequality, forcing closure. Split the given
exponent into label-independent terms conjugated by controlled swaps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction

open Circuit CAT ComplexGL Alphabet
open scoped BigOperators

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

lemma cost_parallelogram (a : T.Room X Q) {g h : X → ComplexGL Q} (c : Commute g h) :
    T.cost a (g*h) ^ 2 + T.cost a (g*h⁻¹) ^ 2 ≤
      2 * T.cost a g ^ 2 + 2 * T.cost a h ^ 2 := by
  have hdist : dist (T.turn g a) (T.turn h a) = dist (T.turn (g*h⁻¹) a) a := by
    rw [← T.dist_turn h⁻¹, turn_inv_turn, ← turn_mul, c.inv_right.eq]
  have p := cross_le a (T.turn g a) (T.turn h a) (T.turn (g*h) a)
  unfold cross at p

  have e : dist (T.turn g a) (T.turn (g*h) a) = dist a (T.turn h a) := by
    rw [turn_mul, dist_turn]
  have e' : dist (T.turn h a) (T.turn (g*h) a) = dist a (T.turn g a) := by
    rw [c.eq, turn_mul, dist_turn]
  rw [hdist, e, e', dist_comm a (T.turn g a), dist_comm a (T.turn h a),
    dist_comm a (T.turn (g*h) a)] at p
  unfold cost
  linarith

lemma bill_parallelogram (x : A X) (t : ℝ) {g h : X → ComplexGL Q} (c : Commute g h) :
    T.bill x t (g*h) ^ 2 + T.bill x t (g*h⁻¹) ^ 2 ≤
      2 * T.bill x t g ^ 2 + 2 * T.bill x t h ^ 2 := by
  simp only [← cost_screen]
  exact T.cost_parallelogram _ c

/-- Exponent has matched bill. -/
def Matched (x : A X) (t : ℝ) (d : X → Q → ℂ) : Prop :=
  T.bill x t (wave ∘ d) = T.bill (A.anchor X t) t (wave ∘ d)

lemma matched_const (x : A X) (t : ℝ) (d : Q → ℂ) :
    T.Matched x t (fun _ => d) :=
  T.bill_const ..

section Wave

omit [Alphabet X] [Alphabet Q] in
private lemma comp_add (d e : X → Q → ℂ) :
    wave ∘ (d + e) = wave ∘ d * (wave ∘ e) := funext fun _ => wave_add ..

omit [Alphabet X] [Alphabet Q] in
private lemma comp_neg (d : X → Q → ℂ) :
    wave ∘ (-d) = (wave ∘ d)⁻¹ := funext fun _ => wave_neg ..

lemma bill_anchor_wave_nsmul (t : ℝ) (n : ℕ) (d : X → Q → ℂ) :
    T.bill (A.anchor X t) t (wave ∘ (n • d)) =
      n * T.bill (A.anchor X t) t (wave ∘ d) := by
  let := Fintype.ofFinite X
  apply (sq_eq_sq₀ (T.bill_nonneg ..) (mul_nonneg (by positivity) (T.bill_nonneg ..))).mp
  simp only [Function.comp_def]
  rw [bill_anchor_wave_sq, mul_pow, bill_anchor_wave_sq]
  have h (x q) : ((n • d) x q).re = (n:ℝ) * (d x q).re := by simp
  unfold driftSq
  simp_rw [h, mul_pow (n:ℝ), ← Finset.mul_expect]
  ring

lemma bill_anchor_wave_le (x : A X) (t : ℝ) (d : X → Q → ℂ) :
    T.bill (A.anchor X t) t (wave ∘ d) ≤ T.bill x t (wave ∘ d) := by
  have h (n : ℕ) :
      T.bill x t (wave ∘ (n • d)) ≤ n * T.bill x t (wave ∘ d) := by
    induction n with
    | zero =>
      rw [zero_smul, show wave ∘ (0 : X → Q → ℂ) = 1 from funext fun _ => wave_zero]
      simp
    | succ n ih =>
      rw [add_smul, one_smul, comp_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (T.bill_mul ..).trans (add_le_add ih le_rfl)
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt
    (2 * dist (A.anchor X t) x /
     (T.bill (A.anchor X t) t (wave ∘ d) - T.bill x t (wave ∘ d)))
  have h₀ := T.bill_dist (A.anchor X t) x t (wave ∘ (n • d))
  rw [bill_anchor_wave_nsmul] at h₀
  linarith [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hn, h n]

lemma bill_anchor_parallelogram (t : ℝ) (d e : X → Q → ℂ) :
    T.bill (A.anchor X t) t (wave ∘ (d + e)) ^ 2 +
      T.bill (A.anchor X t) t (wave ∘ (d - e)) ^ 2 =
    2 * T.bill (A.anchor X t) t (wave ∘ d) ^ 2 +
      2 * T.bill (A.anchor X t) t (wave ∘ e) ^ 2 := by
  let := Fintype.ofFinite X

  simp only [Function.comp_def, bill_anchor_wave_sq, driftSq, Pi.add_apply, Pi.sub_apply,
    Complex.add_re, Complex.sub_re, add_sq, sub_sq,
    Finset.expect_add_distrib, Finset.expect_sub_distrib]
  ring

variable {T} {x : A X} {t : ℝ} {d e : X → Q → ℂ}

lemma Matched.neg (hd : T.Matched x t d) : T.Matched x t (-d) := by
  unfold Matched
  rw [comp_neg, bill_inv, bill_inv]
  exact hd

lemma Matched.add (hd : T.Matched x t d) (he : T.Matched x t e) : T.Matched x t (d + e) := by
  have p :
      T.bill x t (wave ∘ (d + e)) ^ 2 + T.bill x t (wave ∘ (d - e)) ^ 2 ≤
        2 * T.bill x t (wave ∘ d) ^ 2 + 2 * T.bill x t (wave ∘ e) ^ 2 := by
    rw [comp_add, sub_eq_add_neg, comp_add, comp_neg]
    apply T.bill_parallelogram
    show _ * _ = _ * _
    rw [← comp_add, ← comp_add, add_comm]
  rw [hd, he, ← bill_anchor_parallelogram] at p
  apply le_antisymm _ (T.bill_anchor_wave_le ..)
  apply (sq_le_sq₀ (T.bill_nonneg ..) (T.bill_nonneg ..)).mp
  exact le_of_add_le_add_right (p.trans (add_le_add le_rfl
    (pow_le_pow_left₀ (T.bill_nonneg ..) (T.bill_anchor_wave_le ..) _)))

lemma Matched.sub (hd : T.Matched x t d) (he : T.Matched x t e) : T.Matched x t (d - e) :=
  sub_eq_add_neg d e ▸ hd.add he.neg

lemma Matched.wire (hd : T.Matched x t d) (σ : X → Equiv.Perm Q)
    (hb : T.bill x t (fun a => perm (σ a)) = 0) :
    T.Matched x t (fun a => d a ∘ (σ a).symm) := by
  let g : X → ComplexGL Q := fun a => perm (σ a)
  have e : wave ∘ (fun a => d a ∘ (σ a).symm) = g * (wave ∘ d) * g⁻¹ := by
    funext a
    exact ((perm_conj ..).trans (wire_wave ..)).symm
  have ha : T.bill (A.anchor X t) t g = 0 := T.bill_anchor_uni t fun a => Uni.perm _
  unfold Matched
  rw [e, T.bill_conj _ _ g _ hb, T.bill_conj _ _ g _ ha]
  exact hd

end Wave

/-- A statistic on X can control classical flips at t with no cost. It
suffices to test indicators factoring through the statistic. -/
def Switchable {S : Type} (x : A X) (t : ℝ) (s : X → S) : Prop :=
  ∀ p : X → Bool, (∀ a b, s a = s b → p a = p b) →
    run (byKey fun a => if p a then Equiv.swap false true else 1)
      (x ⊠ A.anchor Bool t) = (x ⊠ A.anchor Bool t)

variable {S : Type} {x : A X} {t : ℝ} {s : X → S}

/-- Switch any unitary involution by one classical mask. -/
lemma bill_switch (hs : Switchable x t s)
    (p : X → Bool) (hp : ∀ a b, s a = s b → p a = p b)
    (g : ComplexGL Q) (hu : Uni g) (hg : g * g = 1) :
    T.bill x t (fun a => if p a then g else 1) = 0 := by

  let f (b : Bool) := if b then g else 1
  let e := byKey fun a => if p a then Equiv.swap false true else 1
  have he : (fun ab : X × Bool => f (p ab.1)) =
      ((f ∘ Prod.snd) ∘ e) * (f ∘ Prod.snd) := by
    funext ⟨a,b⟩
    cases b <;> cases hp : p a <;> simp [f, e, hp, hg]
  have h : T.bill (x ⊠ A.anchor Bool t) t (f ∘ Prod.snd) = 0 := by
    rw [Function.comp_def, T.bill_spectator' x _ _ f]
    apply T.bill_anchor_uni
    intro b
    unfold f
    split
    · exact hu
    · exact Uni.one
  change T.bill x t (fun a => f (p a)) = 0
  rw [← T.bill_spectator x (A.anchor Bool t), he]
  apply le_antisymm ((T.bill_mul ..).trans _) (T.bill_nonneg ..)
  rw [← bill_run, show run e (x ⊠ A.anchor Bool t) = _ from hs p hp, h, add_zero]

lemma matched_single (hs : Switchable x t s)
    (p : X → Bool) (hp : ∀ a b, s a = s b → p a = p b)
    (d : Q → ℂ) (σ : Equiv.Perm Q) (hσ : σ * σ = 1)
    (hd : ∀ q, d (σ q) = -d q) :
    T.Matched x t (fun a => if p a then d else 0) := by
  let r (a : X) := if p a then σ else 1
  have hb : T.bill x t (fun a => perm (r a)) = 0 := by
    have h := T.bill_switch hs p hp (perm σ) (Uni.perm _) (by rw [← map_mul, hσ, map_one])
    simpa [r, apply_ite (⇑(perm (Q := Q)))] using h
  let d' (q : Q) := d q / 2
  have hm := T.matched_const x t d'
  have e : σ.symm = σ := inv_eq_of_mul_eq_one_left hσ
  have f : (fun a => if p a then d else 0) =
      (fun _ => d') - (fun a => d' ∘ (r a).symm) := by
    funext a q
    simp only [Pi.sub_apply, Function.comp_apply, r]
    split
    · simp only [d', e, hd]
      ring
    · exact (sub_self (d' q)).symm
  rw [f]
  exact hm.sub (hm.wire r hb)

lemma matched_pair (hs : Switchable x t s)
    (d : X → Q → ℂ) (hp : ∀ a b, s a = s b → d a = d b)
    (σ : Equiv.Perm Q) (hσ : σ * σ = 1)
    (hd : ∀ a q, d a (σ q) = -d a q) :
    T.Matched x t d := by
  classical
  let R := (Set.finite_range d).toFinset
  have h (r : Finset (Q → ℂ)) (hr : r ⊆ R) :
      T.Matched x t (fun a => if d a ∈ r then d a else 0) := by
    induction r using Finset.induction_on with
    | empty => simpa using T.matched_const x t (0 : Q → ℂ)
    | @insert z r hz ih =>
      obtain ⟨b, rfl⟩ : ∃ b, d b = z := by simpa [R, Set.mem_range] using hr (Finset.mem_insert_self z r)
      have hz' := T.matched_single hs (fun a => decide (d a = d b))
        (fun a c h => by rw [hp a c h]) (d b) σ hσ (hd b)
      simp only [decide_eq_true_eq] at hz'
      have hh := hz'.add (ih (Finset.Subset.trans (Finset.subset_insert (d b) r) hr))
      convert hh using 1
      funext a
      by_cases ha : d a = d b <;> simp [ha, hz]
  have hb := h R fun _ => id
  have e (a) : d a ∈ R := by simp [R]
  simpa [e] using hb

lemma matched_phase (hs : Switchable x t s)
    (w : Q → ℂ) {z : X → ℂ} (hz : ∀ a b, s a = s b → z a = z b) :
    T.fee x t w z = T.fee (A.anchor X t) t w z := by
  let d (a : X) (q : Q × Fin 2) := k * pairFreq w q * z a
  change T.Matched x t d
  let σ := Equiv.prodCongr (Equiv.refl Q) (Equiv.swap (0 : Fin 2) 1)
  apply T.matched_pair hs _ _ σ
  · apply Equiv.ext; intro ⟨a,b⟩; simp [σ]
  · intro a ⟨q,i⟩; fin_cases i <;> simp [σ, d, pairFreq]
  · intro a b h; funext; simp [d, hz a b h]

lemma fee_anchor_transfer (t u : ℝ) (w : Q → ℂ) (z : X → ℂ) :
    T.fee (A.anchor X t) t w z = T.fee (A.anchor X u) u w z := by
  let := Fintype.ofFinite X
  rw [← sq_eq_sq₀ (T.fee_nonneg ..) (T.fee_nonneg ..)]
  unfold fee ticket
  rw [bill_anchor_wave_sq, bill_anchor_wave_sq]

lemma fee_anchor_sq_le [Fintype X] (t : ℝ)
    {w : Q → ℂ} {z : X → ℂ} {b : X → ℝ} (h : ∀ a i, |(w i * z a).re| ≤ b a) :
    T.fee (A.anchor X t) t w z ^ 2 ≤ 2 * (𝔼 a, (b a)^2) := by
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one T.one_le_k
  unfold fee ticket
  rw [bill_anchor_wave_sq]
  unfold driftSq
  calc
    _ ≤ (2 / k^2) * (𝔼 a, k^2 * (b a)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (sub_le_self _ (sq_nonneg _)).trans
      apply Finset.expect_le_expect; rintro a -
      apply Finset.expect_le Finset.univ_nonempty
      rintro ⟨i,j⟩ -
      dsimp only
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sq_le_sq.mpr
      apply le_trans _ (le_abs_self _)
      by_cases e : j = 0 <;> simpa [pairFreq, e, -Complex.mul_re] using h a i
    _ = _ := by rw [← Finset.mul_expect]; field_simp

lemma fee_anchor_sq [Fintype X] (t : ℝ)
    {w : Q → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) (z : X → ℂ) :
    T.fee (A.anchor X t) t w z ^ 2 ≤ 2 * (𝔼 a, ‖z a‖ ^ 2) :=
  T.fee_anchor_sq_le t fun _ i => (Complex.abs_re_le_norm _).trans
    ((norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)).trans_eq
      (one_mul _)))

lemma fee_anchor_le (t : ℝ)
    {w : Q → ℂ} {z : X → ℂ} {b : ℝ} (h : ∀ a i, |(w i * z a).re| ≤ b) :
    T.fee (A.anchor X t) t w z ≤ Real.sqrt 2 * b := by
  let := Fintype.ofFinite X
  have hb : 0 ≤ b := (abs_nonneg _).trans (h (Classical.ofNonempty) (Classical.ofNonempty))
  apply (sq_le_sq₀ (T.fee_nonneg ..) (by positivity)).mp
  refine (T.fee_anchor_sq_le t (b := fun _ => b) h).trans_eq ?_
  simp [mul_pow]

lemma bill_diag_bit (hs : Switchable x t id)
    (d : X → Fin 2 → ℂˣ) (hd : ∀ a, d a 0 * d a 1 = 1)
    (hu : ∀ a i, ‖(d a i : ℂ)‖ = 1) :
    T.bill x t (fun a => ComplexGL.diag (d a)) = 0 := by
  let e (a : X) (i : Fin 2) := (if i = 0 then id else Neg.neg) (Complex.log (d a 0))
  have he : wave ∘ e = fun a => ComplexGL.diag (d a) := by
    funext a
    apply congrArg (⇑ComplexGL.diag)
    funext i
    apply Units.ext
    change Complex.exp (e a i) = _
    have h₀ : (d a 0)⁻¹ = d a 1 := inv_eq_of_mul_eq_one_right (hd a)
    fin_cases i
    · exact Complex.exp_log (Units.ne_zero _)
    · simpa [e, Complex.exp_neg, Complex.exp_log] using congrArg (fun z : ℂˣ => (z : ℂ)) h₀
  have hm := T.matched_pair hs e (fun _ _ h => congrArg e h) (Equiv.swap 0 1)
    (by ext; simp)
    (by intro a i; fin_cases i <;> simp [e])
  rw [← he, hm, he]
  exact T.bill_anchor_uni _ (fun a => Uni.diag (hu a))

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel
