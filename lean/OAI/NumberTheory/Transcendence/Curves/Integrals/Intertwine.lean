module

public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsCore

/-!
# Recovering coefficients of a conjugator

`B * R = L * B`, where `R` has a unit linear coefficient at a letter `i`.
The pure coefficients of `B` at that letter determine all the others; more
precisely there is a reconstruction through degree `n` from the equation
through degree `n+1`. This works over rings and preserves integrality.

We phrase reconstruction in terms of membership in any additive group of
coefficients stable under multiplication by each coefficient of `R` or `L`,
and saturated at the leading unit.
-/

public section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α K : Type*} [CommRing K] {b : Bound}
variable {B L R : Series K α b} {i : α}

private theorem recover_step {S : Type*} [SetLike S K] [AddSubgroupClass S K] (M : S)
    (he : B * R = L * B) (ha : aug L = aug R)
    (hl : ∀ w, ∀ z ∈ M, L w * z ∈ M)
    (hr : ∀ w, ∀ z ∈ M, z * R w ∈ M)
    (hi : ∀ z, z * R [i] ∈ M → z ∈ M)
    (a : α) (l : List α) (hb : b.Allows (l.length+2))
    (short : ∀ w : List α, w.length ≤ l.length → B w ∈ M)
    (rot : B (l ++ [i]) ∈ M) : B (a::l) ∈ M := by
  let w := (a::l) ++ [i]
  -- Drop the terminal and initial scalar terms.
  classical
  have hw : w.length = l.length+2 := by simp [w]
  have hb' : b.Allows w.length := hw.symm ▸ hb
  have hm : (B * R) w - B w * R [] ∈ M := by
    rw [he, mul_apply _ _ hb', ← aug_apply, ← ha, mul_comm (B w)]
    change (∑ p ∈ splits (a::(l++[i])), L p.1 * B p.2)
      - L [] * B (a::(l++[i])) ∈ M
    rw [sum_splits_cons, add_sub_cancel_left]
    refine sum_mem ?_
    rintro ⟨u, v⟩ hv
    apply hl
    cases u with
    | nil => simp at hv; subst v; exact rot
    | cons =>
      have h := split_lengths hv
      simp at h
      exact short v (by omega)
  rw [mul_apply _ _ hb', sum_splits, Finset.sum_range_succ,
    List.take_length, List.drop_length, add_sub_cancel_right, hw,
    Finset.sum_range_succ] at hm
  have hs : ∑ x ∈ Finset.range (l.length+1), B (w.take x) * R (w.drop x) ∈ M :=
    sum_mem (fun x hx => hr _ _ (short _ (by
      simp only [List.length_take]; have := Finset.mem_range.mp hx; omega)))
  apply hi
  have h := sub_mem hm hs
  simpa [w] using h

theorem recover {S : Type*} [SetLike S K] [AddSubgroupClass S K] (M : S)
    (he : B * R = L * B) (ha : aug L = aug R)
    (hl : ∀ w, ∀ z ∈ M, L w * z ∈ M)
    (hr : ∀ w, ∀ z ∈ M, z * R w ∈ M)
    (hi : ∀ z, z * R [i] ∈ M → z ∈ M)
    (l : List α) (hb : b.Allows (l.length+1))
    (hp : ∀ n ≤ l.length, B (List.replicate n i) ∈ M) : B l ∈ M := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    have short (w : List α) (hw : w.length < l.length) : B w ∈ M :=
      ih w hw (hb.mono (by omega)) (fun n hn => hp n (by omega))
    have main (u : List α) (n : ℕ) (e : u.length + n = l.length) :
        B (u ++ List.replicate n i) ∈ M := by
      induction u generalizing n with
      | nil => exact hp _ (by simp [← e])
      | cons a u rec =>
        simp only [List.length_cons] at e
        rw [List.cons_append]
        refine recover_step M he ha hl hr hi a _ (hb.mono (by
          simp only [List.length_append, List.length_replicate]; omega))
          (fun w hw => short w (by simp at hw; omega)) ?_
        simpa [List.replicate_succ', List.append_assoc] using rec (n+1) (by omega)
    simpa using main l 0 (by simp)

theorem recover_ring {S : Type*} [SetLike S K] [SubringClass S K] (M : S)
    (he : B * R = L * B) (ha : aug L = aug R)
    (hl : ∀ w, L w ∈ M)
    (hr : ∀ w, R w ∈ M)
    (hi : ∃ t ∈ M, R [i] * t = 1)
    (l : List α) (hb : b.Allows (l.length+1))
    (hp : ∀ n ≤ l.length, B (List.replicate n i) ∈ M) : B l ∈ M := by
  obtain ⟨t, ht, e⟩ := hi
  exact recover (i := i) M he ha
    (fun w _ hz => mul_mem (hl w) hz)
    (fun w _ hz => mul_mem hz (hr w))
    (fun z hz => show z ∈ M by
      simpa [mul_assoc, e] using mul_mem (show z * R [i] ∈ M from hz) ht) l hb hp

theorem intertwine_unique {B' : Series K α b}
    (he : B * R = L * B) (he' : B' * R = L * B') (ha : aug L = aug R)
    (hi : IsUnit (R [i]))
    (l : List α) (hb : b.Allows (l.length+1))
    (hp : ∀ n ≤ l.length, B (List.replicate n i) = B' (List.replicate n i)) :
    B l = B' l := by
  rw [← sub_eq_zero, ← sub_apply]
  change (B-B') l ∈ (⊥ : AddSubgroup K)
  refine recover (i := i) ⊥ (by rw [sub_mul, mul_sub, he, he']) ha ?_ ?_ ?_ l hb ?_ <;>
    simp [hi.mul_left_eq_zero, sub_eq_zero]
  exact hp

end OAI.NumberTheory.Transcendence.Curves.Series

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {R S α : Type*} [Semiring R] [Semiring S] {b : Bound}

theorem exists_map_iff (φ : R →+* S) (g : Series S α b) :
    (∃ f, map φ f = g) ↔ ∀ l, g l ∈ Set.range φ := by
  constructor
  · rintro ⟨f, rfl⟩ l
    rw [map_apply]
    exact Set.mem_range_self _
  · intro h
    choose u hu using h
    exact ⟨of u, ext fun l hl => by rw [map_apply, of_apply _ hl, hu]⟩

theorem mul_mem_coeff {T : Type*} [SetLike T R] [SubsemiringClass T R] (M : T)
    {f g : Series R α b} (hf : ∀ l, f l ∈ M) (hg : ∀ l, g l ∈ M) (l : List α) :
    (f * g) l ∈ M := by
  by_cases hl : b.Allows l.length
  · rw [mul_apply _ _ hl]
    exact sum_mem (fun _ _ => mul_mem (hf _) (hg _))
  · rw [apply_long _ hl]; exact zero_mem _

end OAI.NumberTheory.Transcendence.Curves.Series
