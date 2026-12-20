module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


/-!
We isolate an abstract monoid LP. The monoid will be product of
ready desks up to reindexing. This is how we avoid having to
evaluate credits directly on scaled multi-output recipes.
-/

variable {R : Type*} [AddCommMonoid R]

structure Admissible (B m : R → ℝ) : Prop where
  nonneg (x) : 0 ≤ m x
  le (x) : m x ≤ B x
  add (x y) : m x + m y ≤ m (x+y)

/-- A nonnegative superadditive credit under ceiling B, tight up to blocking. -/
structure Credit (B m : R → ℝ) : Prop extends Admissible B m where
  tight (x : R) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (y : R), 0 < n ∧ B (n • x + y) < n * (m x + ε) + m y

namespace Credit

variable {B m : R → ℝ}

/-! ### Admissible credit from an earning relation -/

private lemma envelope (P : R → ℝ → Prop)
    (nonneg : ∀ x, ∃ t ≥ 0, P x t)
    (le : ∀ {x t}, P x t → t ≤ B x)
    (add : ∀ {x y t s}, P x t → P y s → ∃ u ≥ t+s, P (x+y) u) :
    ∃ m, Admissible B m ∧ ∀ {x t}, P x t → t ≤ m x := by
  let m (x : R) := sSup {t | P x t}
  have hi {x t} (h : P x t) : t ≤ m x := le_csSup ⟨B x, fun _ => le⟩ h
  have lo {x t} (h : ∀ s, P x s → s ≤ t) : m x ≤ t := by
    obtain ⟨s,_,hs⟩ := nonneg x
    exact csSup_le ⟨s,hs⟩ h
  refine ⟨m,⟨?_, fun _ => lo (fun _ => le), ?_⟩, hi⟩
  · intro x
    obtain ⟨t,pos,h⟩ := nonneg x
    exact pos.trans (hi h)
  · intro x y
    apply add_le_of_le_sub_right
    apply lo
    intro t ht
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    apply lo
    intro s hs
    rw [le_sub_iff_add_le']
    obtain ⟨_,h,h'⟩ := add ht hs
    exact h.trans (hi h')

private lemma adjoin (h : Admissible B m) (x : R) (t : ℝ)
    (hB : ∀ (n : ℕ) (y : R), n * t + m y ≤ B (n • x + y)) :
    ∃ m', Admissible B m' ∧ m ≤ m' ∧ t ≤ m' x := by
  let P (z : R) (s : ℝ) :=
    ∃ (n : ℕ) (y : R), z = n • x + y ∧ s = n * t + m y
  have base (y) : P y (m y) := ⟨0,y,by simp⟩
  obtain ⟨m',h',u⟩ := envelope (B := B) P
    (fun y => ⟨_,h.nonneg y,base y⟩)
    (by rintro _ _ ⟨n,y,rfl,rfl⟩; apply hB) (by
      rintro _ _ _ _ ⟨n,y,rfl,rfl⟩ ⟨n',y',rfl,rfl⟩
      refine ⟨(↑(n+n') : ℝ)*t+m (y+y'), ?_, n+n', y+y', ?_, rfl⟩
      · rw [Nat.cast_add,add_mul,add_add_add_comm]
        exact add_le_add le_rfl (h.add _ _)
      · rw [add_smul,add_add_add_comm])
  have w : t + m 0 ≤ m' x := u ⟨1,0,by simp⟩
  exact ⟨m', h', fun y => u (base y), (le_add_of_nonneg_right (h.nonneg 0)).trans w⟩

private lemma of_maximal (h : Maximal (Admissible B) m) : Credit B m := by
  refine ⟨h.1, fun x ε hε => ?_⟩
  by_contra! h'
  obtain ⟨m',ok,le,u⟩ := adjoin h.1 x (m x + ε) (by
    rintro (_|n) y
    · simpa using h.1.le y
    · exact h' _ _ (Nat.succ_pos _))
  exact (lt_add_of_pos_right _ hε).not_ge (u.trans (h.2 ok le x))

theorem exists_credit (hB : ∀ x, 0 ≤ B x) : ∃ m, Credit B m := by
  let s := {m | Admissible B m}
  have chain (c) (sub : c ⊆ s) (ord : IsChain (· ≤ ·) c) (m₀) (h₀ : m₀ ∈ c) :
      ∃ u ∈ s, ∀ v ∈ c, v ≤ u := by
    let P (x : R) (t) := ∃ m ∈ c, t = m x
    obtain ⟨u,h,g⟩ := envelope (B := B) P
      (fun x => ⟨_, (sub h₀).nonneg x, m₀, h₀, rfl⟩)
      (by rintro x _ ⟨m,hm,rfl⟩; exact (sub hm).le x)
      (by
        rintro x y _ _ ⟨m,hm,rfl⟩ ⟨m',hm',rfl⟩
        obtain ⟨k,hk,h,j⟩ := ord.directedOn _ hm _ hm'
        exact ⟨_,(add_le_add (h x) (j y)).trans ((sub hk).add x y),k,hk,rfl⟩)
    exact ⟨u,h,fun m hm _ => g ⟨m,hm,rfl⟩⟩
  obtain ⟨m,_,h⟩ := zorn_le_nonempty₀ s chain (fun _ => 0)
    ⟨fun _ => le_rfl,hB,by simp⟩
  exact ⟨m,of_maximal h⟩

theorem nsmul (h : Credit B m) (x : R) (n : ℕ) :
    n * m x ≤ m (n • x) := by
  induction n with
  | zero => simpa using h.nonneg 0
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,succ_nsmul]
    exact (add_le_add ih le_rfl).trans (h.add ..)

/-- Contextual ceiling monotonicity implies credit monotonicity. -/
theorem mono (h : Credit B m) {x y} (hB : ∀ z, B (x+z) ≤ B (y+z)) :
    m x ≤ m y := by
  have L (n : ℕ) (z : R) : B (n • x + z) ≤ B (n • y + z) := by
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,add_assoc,succ_nsmul,add_assoc]
      refine (ih (x+z)).trans ?_
      rw [add_left_comm,add_left_comm _ y]
      exact hB _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,z,pos,t⟩ := h.tight y ε hε
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr pos : (0:ℝ) < n)
  apply le_of_add_le_add_right (a := m z)
  exact le_trans (add_le_add (h.nsmul x n) le_rfl) <|
    (h.add ..).trans ((h.le _).trans ((L n z).trans t.le))

end Credit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
