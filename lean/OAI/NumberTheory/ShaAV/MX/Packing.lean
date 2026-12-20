module

public import OAI.NumberTheory.ShaAV.SF.Jets.FiniteAPI

/-!
# Packing indices

A generic finite-set lemma for replicating and padding indices with
weights. The edge compatibility required by the page spacing
argument (`FitsPad`) follows if each weight bucket has low mass.

Idea: keep a running count through the buckets and pack consecutive
ranges into the paged array, flush against the far end. With page
size at least twice the largest bucket, a weight increase of at most
m (>0) can increase page index by at most m.
-/

public section
noncomputable section

namespace SAV.MX.Packing

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets OAI.NumberTheory.ShaFiniteness.Jets.Raw

variable {I : Type} [Finite I] (q : I → ℕ)

/-- Number of entries in buckets before bucket k. -/
@[expose] def count (k : ℕ) : ℕ := Nat.card {x // q x < k}

lemma count_succ (k : ℕ) :
    count q (k+1) = count q k + Nat.card {x // q x = k} := by
  rw [count, count, ← Nat.card_sum]
  symm
  apply Nat.card_congr
  exact
    { toFun := Sum.elim
        (fun x => ⟨x.1, Nat.lt_succ_of_lt x.2⟩)
        (fun x => ⟨x.1, x.2.trans_lt (Nat.lt_succ_self _)⟩)
      invFun := fun x => if h : q x.1 < k then .inl ⟨x.1,h⟩ else
        .inr ⟨x.1, by have := x.2; omega⟩
      left_inv := by
        rintro (x|x)
        · simp [x.2]
        · simp [x.2]
      right_inv := by intro x; beta_reduce; split <;> rfl }

lemma count_mono : Monotone (count q) :=
  monotone_nat_of_le_succ fun k => by rw [count_succ]; omega

lemma count_le (k : ℕ) : count q k ≤ Nat.card I :=
  Nat.card_le_card_of_injective _ Subtype.val_injective

omit [Finite I] in lemma count_end {k : ℕ} (hk : ∀ x, q x < k) :
    count q k = Nat.card I :=
  Nat.card_congr
    ⟨Subtype.val, fun x => ⟨x,hk x⟩, fun _ => rfl, fun _ => rfl⟩

omit [Finite I] in lemma count_zero : count q 0 = 0 := by
  unfold count
  letI : IsEmpty {x // q x < 0} := ⟨fun x => Nat.not_lt_zero _ x.2⟩
  simp

private def rank (x : I) : ℕ :=
  count q (q x) + (Finite.equivFin {y // q y = q x} ⟨x,rfl⟩).val

private lemma rank_bounds (x : I) :
    count q (q x) ≤ rank q x ∧ rank q x < count q (q x + 1) := by
  unfold rank
  rw [count_succ]
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left (Fin.isLt _) _⟩

private lemma rank_formula (x : I) {k : ℕ} (h : q x = k) :
    rank q x = count q k + (Finite.equivFin {y // q y = k} ⟨x,h⟩).val := by
  subst k; rfl

private lemma rank_injective : Function.Injective (rank q) := by
  intro x y h
  have hs : ∀ a b, q a < q b → rank q a < rank q b :=
    fun a b hab => (rank_bounds q a).2.trans_le
      ((count_mono q hab).trans (rank_bounds q b).1)
  rcases lt_trichotomy (q x) (q y) with hl | he | hg
  · exact ((hs x y hl).ne h).elim
  · rw [rank_formula q x he, rank_formula q y rfl] at h
    exact congrArg Subtype.val
      ((Finite.equivFin _).injective <| Fin.ext <| Nat.add_left_cancel h)
  · exact ((hs y x hg).ne h.symm).elim

private lemma count_add {c : ℕ}
    (hb : ∀ k, 2 * Nat.card {x // q x = k} ≤ c)
    (k d : ℕ) : 2 * count q (k+d) ≤ 2 * count q k + c * d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, Nat.add_succ k, ← Nat.add_assoc _ (c * d), count_succ, Nat.mul_add]
    exact Nat.add_le_add ih (hb _)

/-- Pack into j pages of capacity c, with controlled change of page
and the correct end behavior provided each bucket is small. -/
theorem pack (j c : ℕ) (hc : 0 < c) (hfit : Nat.card I ≤ j * c) :
    ∃ f : I ↪ Fin c × Fin j, (∀ k, 2 * Nat.card {x // q x = k} ≤ c) →
      (∀ x y (m : ℕ), 0 < m → q y ≤ q x + m → (f y).2.val ≤ (f x).2.val + m) ∧
      (∀ x (m k : ℕ), (∀ y, q y < k) → k ≤ q x + m → j ≤ (f x).2.val + m) := by
  let off := j * c - Nat.card I
  have hoff : off + Nat.card I = j * c := Nat.sub_add_cancel hfit
  let e : I ↪ Fin (j * c) :=
    { toFun := fun x => ⟨off + rank q x, by
        have := (rank_bounds q x).2.trans_le (count_le q _)
        omega⟩
      inj' := fun _ _ h => rank_injective q (Nat.add_left_cancel (congrArg Fin.val h)) }
  let read : Fin (j * c) ≃ Fin c × Fin j :=
    finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  refine ⟨e.trans read.toEmbedding, fun hb => ⟨?_, ?_⟩⟩
  · intro x y m hm h
    change (off + rank q y)/c ≤ (off + rank q x)/c + m
    rw [← Nat.add_mul_div_left _ _ hc]
    apply Nat.div_le_div_right
    have h' : q y + 1 ≤ q x + 2*m := by omega
    have h₁ := count_add q hb (q x) (2*m)
    rw [Nat.mul_left_comm c 2] at h₁
    have h₂ := (rank_bounds q y).2.trans_le (count_mono q h')
    have h₃ := (rank_bounds q x).1
    omega
  · intro x m k hk h
    change j ≤ (off + rank q x)/c + m
    rw [← Nat.add_mul_div_left _ _ hc, Nat.le_div_iff_mul_le hc]
    have h₁ := count_add q hb (q x) m
    have h₂ := count_mono q h
    rw [count_end q hk] at h₂
    have h₃ := (rank_bounds q x).1
    omega

omit [Finite I] in
lemma pack_copies {j c n : ℕ} (hj : 0 < j) (hfit : n * Nat.card I ≤ j * c)
    (hb : ∀ k, 2 * j * Nat.card {x // q x = k} ≤ Nat.card I) (k) :
    2 * Nat.card {p : Fin n × I // q p.2 = k} ≤ c := by
  let e : {p : Fin n × I // q p.2 = k} ≃ Fin n × {x // q x = k} :=
    ⟨fun p => (p.1.1, ⟨p.1.2,p.2⟩), fun p => ⟨(p.1,p.2.1),p.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fin]
  apply (Nat.le_of_mul_le_mul_left _ hj)
  calc
    _ = n * (2 * j * Nat.card {x // q x = k}) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left n (hb k)).trans hfit

theorem fitsPad {g j : ℕ} {J : Type} [Fintype J] [Nonempty J]
    (wt : J → ℝ) (edge : ℝ) (fek : Prop) (ε : ℝ) (hj : 0 < j)
    (hlow : (Nat.card J : ℝ) ≤ ε * ((j : ℝ) * j^(g+1)))
    (hb : fek →
      (∀ x, 0 ≤ wt x ∧ ⌊wt x⌋₊ < ⌊edge⌋₊) ∧
      (∀ k, 2 * j * Nat.card {x // ⌊wt x⌋₊ = k} ≤ Nat.card J)) :
    FitsPad g j wt edge fek ε := by
  let c := j^(g+1)
  let n := j * c / Nat.card J
  have hfit : n * Nat.card J ≤ j * c := Nat.div_mul_le_self ..
  have hcount : j * c ≤ n * Nat.card J + Nat.card J := by
    have h := Nat.mod_lt (j * c) (Nat.card_pos (α := J))
    have h' : (j * c) % Nat.card J + n * Nat.card J = j * c := by
      rw [Nat.mul_comm n]
      exact Nat.mod_add_div ..
    omega
  refine ⟨n, ?_, ?_⟩
  · have hPad : Fintype.card (PadV g j) = j * c := by simp [PadV, c, Nat.mul_comm]
    rw [hPad, ← Nat.card_eq_fintype_card]
    have hlow' : (Nat.card J : ℝ) ≤ ε * ((j * c : ℕ) : ℝ) := by
      simpa [c] using hlow
    have hcount' : ((j * c : ℕ) : ℝ) ≤ n * (Nat.card J : ℝ) + Nat.card J := by
      exact_mod_cast hcount
    linarith only [hcount', hlow']
  let q : Fin n × J → ℕ := fun p => ⌊wt p.2⌋₊
  have hprod : Nat.card (Fin n × J) ≤ j * c := by
    rw [Nat.card_prod, Nat.card_fin]
    exact hfit
  obtain ⟨f,hf⟩ := pack q j c (pow_pos hj _) hprod
  refine ⟨f, fun h => ?_⟩
  obtain ⟨he,hb'⟩ := hb h
  obtain ⟨fst,snd⟩ := hf (pack_copies _ hj hfit hb')
  constructor
  · intro s x y m hm h
    have hn := Nat.floor_mono h
    rw [Nat.floor_add_natCast (he x).1] at hn
    exact fst (s,x) (s,y) m hm hn
  · intro s x m h
    have hn := Nat.floor_mono h
    rw [Nat.floor_add_natCast (he x).1] at hn
    exact snd (s,x) m ⌊edge⌋₊ (fun y => (he y.2).2) hn

end SAV.MX.Packing
