module

public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Set.Finite.Lattice

/-!
# The one-color slot monoid

Finitely supported permutation with labels (words) on the source indices;
multiplication in time order. We only need the injectivity of the destination,
not its inverse, here.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

structure Rotor (Λ : Type) where
  dst : ℕ → ℕ
  lab : ℕ → List Λ
  inj : Function.Injective dst
  finite : Set.Finite {k | ¬(dst k = k ∧ lab k = [])}

namespace Rotor

variable {Λ : Type}

@[ext] theorem ext {r t : Rotor Λ} (hdst : ∀ k, r.dst k = t.dst k)
    (hlab : ∀ k, r.lab k = t.lab k) : r = t := by
  cases r; cases t
  congr <;> apply funext <;> assumption

def supp (r : Rotor Λ) : Set ℕ := {k | ¬(r.dst k = k ∧ r.lab k = [])}

def On (r : Rotor Λ) (s : Set ℕ) : Prop :=
  ∀ ⦃k⦄, k ∉ s → r.dst k = k ∧ r.lab k = []

theorem on_supp (r : Rotor Λ) : r.On r.supp := fun _ hk => not_not.mp hk

variable {r t : Rotor Λ} {s u : Set ℕ}

theorem On.mono (h : r.On s) (hs : s ⊆ u) : r.On u :=
  fun _ hk => h fun hm => hk (hs hm)

theorem On.maps (h : r.On s) : Set.MapsTo r.dst s s := by
  intro i hi
  by_contra ho
  exact ho ((r.inj (h ho).1).symm ▸ hi)

private theorem mk_fin {d : ℕ → ℕ} {l : ℕ → List Λ} (hs : s.Finite)
    (h : ∀ k ∉ s, d k = k ∧ l k = []) :
    Set.Finite {k | ¬(d k = k ∧ l k = [])} :=
  hs.subset fun k hk => by_contra fun kn => hk (h k kn)

instance : One (Rotor Λ) :=
  ⟨⟨id, fun _ => [], Function.injective_id, by simp⟩⟩

instance : Mul (Rotor Λ) where
  mul r t :=
    { dst := fun k => t.dst (r.dst k)
      lab := fun k => r.lab k ++ t.lab (r.dst k)
      inj := t.inj.comp r.inj
      finite := by
        apply mk_fin (s := r.supp ∪ t.supp) (r.finite.union t.finite)
        intro k hk
        obtain ⟨dr, lr⟩ := r.on_supp (k := k) fun h => hk (.inl h)
        obtain ⟨dt, lt⟩ := t.on_supp (k := k) fun h => hk (.inr h)
        simp [dr, lr, dt, lt] }

@[simp] theorem one_dst (k) : (1 : Rotor Λ).dst k = k := rfl
@[simp] theorem one_lab (k) : (1 : Rotor Λ).lab k = [] := rfl
@[simp] theorem mul_dst (r t : Rotor Λ) (k) : (r*t).dst k = t.dst (r.dst k) := rfl
@[simp] theorem mul_lab (r t : Rotor Λ) (k) : (r*t).lab k = r.lab k ++ t.lab (r.dst k) := rfl

instance : Monoid (Rotor Λ) where
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp

theorem one_on : (1 : Rotor Λ).On s := fun _ _ => ⟨rfl, rfl⟩

theorem On.eq_one (h : r.On ∅) : r = 1 :=
  ext (fun _ => (h (by simp)).1) fun _ => (h (by simp)).2

theorem On.mul (h : r.On s) (h' : t.On s) : (r*t).On s := by
  intro k hk
  simp [(h hk).1, (h hk).2, (h' hk).1, (h' hk).2]

theorem On.comm (h : r.On s) (h' : t.On u) (hs : Disjoint s u) : r*t = t*r := by
  rw [Set.disjoint_left] at hs
  have key (k) : (r*t).dst k = (t*r).dst k ∧ (r*t).lab k = (t*r).lab k := by
    by_cases hk : k ∈ s
    · obtain ⟨d, l⟩ := h' (hs hk)
      obtain ⟨d', l'⟩ := h' (hs (h.maps hk))
      simp [d, l, d', l']
    · obtain ⟨d, l⟩ := h hk
      have hnt : t.dst k ∉ s := by
        by_cases hk' : k ∈ u
        · exact fun hm => hs hm (h'.maps hk')
        rw [(h' hk').1]
        exact hk
      obtain ⟨d', l'⟩ := h hnt
      simp [d, l, d', l']
  exact ext (fun k => (key k).1) fun k => (key k).2

@[simp] theorem unit_lab (p : (Rotor Λ)ˣ) (k) : p.val.lab k = [] := by
  have h := congrArg (fun r : Rotor Λ => r.lab k) p.val_inv
  simpa using (List.append_eq_nil_iff.mp h).1

variable (f : ℕ ↪ ℕ)

private def move (r : Rotor Λ) : Rotor Λ where
  dst := Function.extend f (fun k => f (r.dst k)) id
  lab := Function.extend f r.lab (fun _ => [])
  inj := by
    intro i j hij
    by_cases hi : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hi
      rw [f.injective.extend_apply] at hij
      by_cases hj : j ∈ Set.range f
      · obtain ⟨l, rfl⟩ := hj
        rw [f.injective.extend_apply] at hij
        rw [r.inj (f.injective hij)]
      · rw [Function.extend_apply' _ _ _ hj] at hij
        exact (hj ⟨_, hij⟩).elim
    rw [Function.extend_apply' _ _ _ hi] at hij
    by_cases hj : j ∈ Set.range f
    · obtain ⟨l, rfl⟩ := hj
      rw [f.injective.extend_apply] at hij
      exact (hi ⟨_, hij.symm⟩).elim
    rwa [Function.extend_apply' _ _ _ hj] at hij
  finite := by
    apply mk_fin (r.finite.image f)
    intro i hi
    by_cases hi' : i ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hi'
      obtain ⟨d, l⟩ := r.on_supp (k := k) fun h => hi ⟨_, h, rfl⟩
      simp [f.injective.extend_apply, d, l]
    simp [Function.extend_apply' _ _ _ hi']

private theorem move_dst (r : Rotor Λ) (k) : (move f r).dst (f k) = f (r.dst k) :=
  by simp [move, f.injective.extend_apply]

private theorem move_lab (r : Rotor Λ) (k) : (move f r).lab (f k) = r.lab k :=
  by simp [move, f.injective.extend_apply]

private theorem move_on (r : Rotor Λ) : (move f r).On (Set.range f) := by
  intro k hk
  simp [move, Function.extend_apply' _ _ _ hk]

theorem On.ext (hr : r.On s) (ht : t.On s)
    (h : ∀ k ∈ s, r.dst k = t.dst k ∧ r.lab k = t.lab k) : r = t := by
  have h' (k) : r.dst k = t.dst k ∧ r.lab k = t.lab k := by
    by_cases hk : k ∈ s
    · exact h k hk
    simp [(hr hk).1, (hr hk).2, (ht hk).1, (ht hk).2]
  exact Rotor.ext (fun k => (h' k).1) (fun k => (h' k).2)

@[no_expose] def place : Rotor Λ →* Rotor Λ where
  toFun := move f
  map_one' := (move_on f _).ext one_on (by rintro _ ⟨_,rfl⟩; simp [move_dst, move_lab])
  map_mul' _ _ := (move_on f _).ext ((move_on f _).mul (move_on f _)) (by
    rintro _ ⟨_,rfl⟩; simp [move_dst, move_lab])

@[simp] theorem place_dst (r : Rotor Λ) (k) : (place f r).dst (f k) = f (r.dst k) :=
  move_dst f r k
@[simp] theorem place_lab (r : Rotor Λ) (k) : (place f r).lab (f k) = r.lab k :=
  move_lab f r k
theorem place_on (r : Rotor Λ) : (place f r).On (Set.range f) := move_on f r

theorem On.place (h : r.On s) : (Rotor.place f r).On (f '' s) := by
  intro i hi
  by_cases hi' : i ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hi'
    obtain ⟨d, l⟩ := h (k := k) fun hk => hi ⟨_, hk, rfl⟩
    simp [d, l]
  exact place_on f r hi'

@[simp] theorem place_refl (r : Rotor Λ) : place (.refl _) r = r :=
  ext (place_dst (.refl _) r) (place_lab (.refl _) r)

theorem place_trans (g : ℕ ↪ ℕ) (r : Rotor Λ) :
    place (f.trans g) r = place g (place f r) := by
  apply (place_on _ _).ext (((place_on f _).place g).mono ?_)
  · rintro _ ⟨i, rfl⟩
    rw [place_dst, place_lab]
    simp
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i, rfl⟩

variable {f}

theorem place_conj (h : r.On s) (p : (Rotor Λ)ˣ) {g : ℕ ↪ ℕ}
    (hp : ∀ k ∈ s, p.val.dst (f k) = g k) :
    place f r * p.val = p.val * place g r := by
  have hp' {i} (hi : i ∉ f '' s) : p.val.dst i ∉ g '' s := by
    rintro ⟨k, hk, he⟩
    exact hi ⟨_, hk, p.val.inj ((hp k hk).trans he)⟩
  ext i
  · by_cases hi : i ∈ f '' s
    · obtain ⟨k, hk, rfl⟩ := hi
      simp [hp k hk, hp _ (h.maps hk)]

    · simp [(h.place f hi).1, (h.place g (hp' hi)).1]
  · by_cases hi : i ∈ f '' s
    · obtain ⟨k, hk, rfl⟩ := hi
      simp [hp k hk]
    · simp [(h.place f hi).2, (h.place g (hp' hi)).2]

def tag (k : ℕ) (w : List Λ) : Rotor Λ where
  dst := id
  lab i := if i=k then w else []
  inj := Function.injective_id
  finite := by
    apply mk_fin (Set.finite_singleton k)
    intro i hi; simp [show i ≠ k from hi]

@[simp] theorem tag_dst (k) (w : List Λ) (i) : (tag k w).dst i = i := rfl
@[simp] theorem tag_lab (k) (w : List Λ) (i) :
    (tag k w).lab i = if i=k then w else [] := rfl

theorem tag_on {k} (hk : k ∈ s) (w : List Λ) : (tag k w).On s := by
  intro i hi
  simp [show i ≠ k from fun he => hi (he.symm ▸ hk)]

@[simp] theorem tag_nil (k) : tag (Λ := Λ) k [] = 1 := by ext <;> simp

theorem tag_append (k) (w w' : List Λ) : tag k (w ++ w') = tag k w * tag k w' := by
  ext i <;> by_cases i=k <;> simp [*]

@[simp] theorem place_tag (f : ℕ ↪ ℕ) (k) (w : List Λ) :
    place f (tag k w) = tag (f k) w := by
  apply (place_on _ _).ext (tag_on (Set.mem_range_self (f := f) k) w)
  rintro _ ⟨_,rfl⟩
  simp

theorem exists_bound (r : Rotor Λ) : ∃ n, r.On (Set.Iio n) := by
  obtain ⟨n, hn⟩ := r.finite.bddAbove
  exact ⟨n+1, r.on_supp.mono (fun _ h => Nat.lt_succ_of_le (hn h))⟩

instance [Countable Λ] : Countable (Rotor Λ) := by
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion (t := fun n => {r : Rotor Λ | r.On (Set.Iio n)}) ?_).mono
  · exact fun r _ => Set.mem_iUnion.mpr r.exists_bound
  · intro n
    let f (r : Rotor Λ) (k : Fin n) := (r.dst k, r.lab k)
    exact Set.countable_of_injective_of_countable_image (f := f)
      (fun _ hr _ ht h => On.ext hr ht fun k hk => Prod.mk.inj (congrFun h ⟨k,hk⟩))
      (Set.to_countable _)

-- Extending finite partial permutations.

private def swap (a b : ℕ) : Rotor Λ where
  dst := Equiv.swap a b
  lab _ := []
  inj := (Equiv.swap a b).injective
  finite := by
    apply mk_fin ((Set.finite_singleton b).insert a)
    intro i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
    exact ⟨Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, rfl⟩

private theorem swap_swap (a b : ℕ) : (swap a b : Rotor Λ) * swap a b = 1 := by
  ext <;> simp [swap]

theorem extend (n : ℕ) {a b : ℕ → ℕ} (ha : Set.InjOn a (Set.Iio n))
    (hb : Set.InjOn b (Set.Iio n)) :
    ∃ p : (Rotor Λ)ˣ, (n = 0 → p = 1) ∧ ∀ i < n, p.val.dst (a i) = b i := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    have hsub : Set.Iio n ⊆ Set.Iio (n+1) := fun _ h => Nat.lt_succ_of_lt h
    obtain ⟨p, _, hp⟩ := ih (ha.mono hsub) (hb.mono hsub)
    let q : (Rotor Λ)ˣ :=
      ⟨swap (p.val.dst (a n)) (b n), swap _ _, swap_swap _ _, swap_swap _ _⟩
    refine ⟨p*q, by simp, ?_⟩
    intro i hi
    change Equiv.swap _ (b n) (p.val.dst (a i)) = b i
    obtain rfl|hil := (Nat.le_of_lt_succ hi).eq_or_lt
    · exact Equiv.swap_apply_left _ _
    rw [Equiv.swap_apply_of_ne_of_ne]
    · exact hp i hil
    · exact fun h => hil.ne (ha hi (Nat.lt_succ_self n) (p.val.inj h))
    · rw [hp i hil]
      exact fun h => hil.ne (hb hi (Nat.lt_succ_self n) h)

end Rotor

end OAI.Probability.Langlands.Amal
