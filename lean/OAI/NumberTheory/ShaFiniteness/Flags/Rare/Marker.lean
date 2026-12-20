module

public import OAI.NumberTheory.ShaFiniteness.Flags.Reading

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Rare

private lemma pow_est {n m : ℕ} (h : 2 * n ≤ m) :
    (m + 1) ^ n ≤ 2 * m ^ n := by
  have h' : (2:ℝ) * n ≤ m := by exact_mod_cast h
  have p : 0 < (m:ℝ) + 1 := by positivity
  have e : 1 + (-1) / ((m:ℝ) + 1) = m / ((m:ℝ) + 1) := by field_simp; ring
  have k : (1:ℝ) / 2 ≤ (1 + (-1) / ((m:ℝ) + 1)) ^ n := by
    refine le_trans ?_ (one_add_mul_le_pow ((le_div_iff₀ p).mpr (by linarith)) n)
    field_simp
    linarith
  rw [e, div_pow, div_le_div_iff₀ (by norm_num) (pow_pos p _), one_mul, mul_comm] at k
  exact_mod_cast k

variable {n : ℕ} {A : Type*}

private lemma embed [Finite A] (h : 2 * n ≤ Nat.card A) :
    Nonempty ({x : Fin n → Option A // ¬ ∀ i, x i ≠ none} ↪ (Fin n → A)) := by
  classical
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card] at h
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_subtype_compl, Nat.sub_le_iff_le_add]
  calc
    _ ≤ Fintype.card (Fin n → A) + Fintype.card (Fin n → A) := by
      rw [← two_mul, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_option, Fintype.card_fin]
      exact pow_est h
    _ ≤ _ := by
      refine Nat.add_le_add_left (Fintype.card_le_of_injective
        (fun x => ⟨fun i => some (x i), fun _ => Option.some_ne_none _⟩) ?_) _
      intro x y e
      exact funext fun i => Option.some.inj (congrFun (congrArg Subtype.val e) i)

/-- Pack a difference signal D on a square, occurring only at doubly
marked letters, so that on the nonzero locus it becomes both row-readable
and column-readable after permutation. -/
lemma packing [Finite A] (a : A) (h : 2 * n ≤ Nat.card A)
    (D : ((Fin n → A) × (Fin n → A)) → Fin n → Bool)
    (hd : ∀ x i, D x i = true → x.1 i = a ∧ x.2 i = a) :
    ∃ p : Equiv.Perm ((Fin n → A) × (Fin n → A)),
    ∃ g : (Fin n → A) → Fin n → Bool,
      ∀ x, D x ≠ (fun _ => false) → g (p x).1 = D x ∧ g (p x).2 = D x := by
  obtain ⟨e⟩ := embed h
  let S := {x // D x ≠ fun _ => false}
  let T := {x : Fin n → Option A // ¬ ∀ i, x i ≠ none}
  let c (x : S) (r : Fin n → A) : T :=
    ⟨fun i => if D x.val i then none else some (r i),
      fun k => x.property (funext fun i => by simpa using k i)⟩
  let f (x : S) := (e (c x x.val.1), e (c x x.val.2))
  let b (t : T) (i) := (t.val i).getD a
  have inv (x : S) (r) (hr : ∀ i, D x.val i = true → r i = a) : b (c x r) = r := by
    funext i
    cases hi : D x.val i with
    | true => simp [b,c,hi,hr i hi]
    | false => simp [b,c,hi]
  have hf : Function.Injective f := by
    intro x y xy
    have h1 (x : S) := inv x x.val.1 (fun _ hi => (hd _ _ hi).1)
    have h2 (x : S) := inv x x.val.2 (fun _ hi => (hd _ _ hi).2)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [← h1 x, ← h1 y]
      exact congrArg b (e.injective (congrArg Prod.fst xy))
    · rw [← h2 x, ← h2 y]
      exact congrArg b (e.injective (congrArg Prod.snd xy))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hf
  let g := Function.extend e (fun (t : T) i => (t.val i).isNone) (fun _ _ => false)
  have hg (x : S) (r) : g (e (c x r)) = D x.val := by
    unfold g
    rw [ e.injective.extend_apply]
    funext i
    cases hi : D x.val i <;> simp [c,hi]
  refine ⟨p,g,fun x hx => ?_⟩
  rw [show p x = f ⟨x,hx⟩ from hp ⟨x,hx⟩]
  exact ⟨hg ⟨x,hx⟩ _, hg ⟨x,hx⟩ _⟩

end OAI.NumberTheory.ShaFiniteness.Rare
