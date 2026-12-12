module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Eliminate

/-!
# Path operations near the two special vertices

We set up a path obstruction to be used for the reduction to binary
words. Paths of vertices are described by their increments and end at
0. Special vertices are 1 and 1+t. The shuffles we'll use insert small
increments (0 or t), which preserve specialness.

We'll vary t. A fixed divisor (x+1 with x the first vertex) can be
cancelled within our obstruction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open Curves

namespace Shores

variable {k : Type*} [Field k]

/-- The slot polynomials for testing. Indices ≥2 can't be seen at
either special vertex. -/
def slot {R : Type*} [CommRing R] (t x : R) : ℕ → R
  | 0 => 1
  | 1 => x+t
  | i+2 => (x+1)*(x+1+t)*x^i

def eval (t : k) (u : List k) : T k ℕ →ₗ[k] k :=
  test (slot t) (path u)

def S (t : k) (P : T k ℕ) (u v : List k) :=
  shuffleSum (fun w => eval t w P) u v

def Tiny (t x : k) := x = 0 ∨ x = t
def Near (t x : k) := x = 1 ∨ x = 1+t
def Small (t : k) (u : List k) := ∀ x ∈ u, Tiny t x

/-- Starts with at least `m` special vertices. -/
def Safe (t : k) : ℕ → List k → Prop
  | 0, _ => True
  | _+1, [] => False
  | m+1, x::u => Near t (x + u.sum) ∧ Safe t m u

/-- Path obstruction with a depth mask.

`Dry 0` considers all second operands. For `Dry m` consider just
operands starting with ≥`m` special vertices.

The basic requirement inserts a nonempty list of small increments.
We also retain vanishing at t=1 for all-small paths even with no
insertions (in `Dry 0` only adds a requirement on the empty path).
-/
def Dry (m : ℕ) (P : T k ℕ) :=
  ∀ t, t ≠ 0 → ∀ u v, Small t u → Safe t m v →
    (u = [] → t = 1 ∧ Small t v) → S t P u v = 0

/-- Depth of a word: number of initial binary slots. -/
def dep : List ℕ → ℕ
  | [] => 0
  | i::w => if i ≤ 1 then dep w + 1 else 0

abbrev Shallow (m : ℕ) (P : T k ℕ) := On (fun w => dep w < m) P

variable {m n : ℕ} {P : T k ℕ}
variable {t x y : k} {u v : List k}

lemma Shallow.residual (h : Shallow (m+1) P) {i} (hi : i ≤ 1) :
    Shallow m (res i P) :=
  (h.tail i).mono (by simp [dep,hi])

lemma Safe.mono (h : Safe t n u) (hle : m ≤ n) : Safe t m u := by
  induction m generalizing n u with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ =>
      cases u with
      | nil => contradiction
      | cons => exact ⟨h.1,ih h.2 (by omega)⟩


lemma Dry.mono (h : Dry m P) (hle : m ≤ n) : Dry n P :=
  fun t ht u v hu hv => h t ht u v hu (hv.mono hle)

lemma small_nil (t : k) : Small t [] := by simp [Small]

lemma small_cons : Small t (x::u) ↔ Tiny t x ∧ Small t u := by simp [Small]

lemma sum_shuffle {w} (h : w ∈ shuffles u v) : w.sum = u.sum + v.sum :=
  (perm_of_mem_shuffles h).sum_eq.trans List.sum_append

@[simp] lemma eval_nil : eval t [] P = P [] := test_empty ..

@[simp] lemma S_left : S t P [] v = eval t v P := by simp [S]
@[simp] lemma S_right : S t P u [] = eval t u P := by simp [S]

lemma dry_zero_iff : Dry 0 P ↔
    P [] = 0 ∧ ∀ t, t ≠ 0 → ∀ u v, Small t u → u ≠ [] → S t P u v = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 one_ne_zero [] [] (small_nil _) trivial (fun _ => ⟨rfl, small_nil _⟩),
      fun t ht u v hu hne => h t ht u v hu trivial (fun e => (hne e).elim)⟩
  · rintro ⟨he,h⟩ t ht u v hu _ h'
    by_cases e : u = []
    · subst u
      by_cases e : v = []
      · simp [e,he]
      · simpa using h t ht v [] (h' rfl).2 e
    · exact h _ ht _ _ hu e

open CharTwo
variable [CharP k 2]

lemma near_one : Near 1 x ↔ Tiny 1 x := by simp [Near,Tiny,or_comm]

lemma Tiny.add (h : Tiny t x) (g : Tiny t y) : Tiny t (x+y) := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simp [Tiny]

lemma Near.add (h : Near t x) (g : Tiny t y) : Near t (x+y) := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simp [Near]

lemma Small.sum (h : Small t u) : Tiny t u.sum := by
  induction u with
  | nil => exact Or.inl rfl
  | cons x u ih =>
    obtain ⟨hx,hu⟩ := small_cons.1 h
    rw [List.sum_cons]
    exact hx.add (ih hu)

lemma Near.slot (h : Near t x) (i) : slot t x (i+2) = 0 := by
  rcases h with rfl|rfl
  · simp [Shores.slot]
  · rw [Shores.slot, add_assoc (1+t) 1 t]; simp

lemma eval_near {z} (hz : Near t z) (e : x + u.sum = z) :
    eval t (x::u) P = eval t u (res 0 P) + (z+t) * eval t u (res 1 P) := by
  induction P using induct_left with
  | one => simp [eval,path]
  | letter i =>
    rcases i with _|_|i
    · simp [eval,path,slot]
    · simp [eval,path,slot,e]
    · simp [eval,path,e,hz.slot]
  | add => simp only [map_add, mul_add, *]; rw [add_add_add_comm]
  | smul => simp [*,mul_add,mul_left_comm]

lemma sum_eval_near {z} (hz : Near t z) (e : x + (u.sum + v.sum) = z) :
    shuffleSum (fun w => eval t (x::w) P) u v =
    S t (res 0 P) u v + (z+t) * S t (res 1 P) u v := by
  rw [shuffleSum_congr (fun w hw => eval_near hz (by rw [sum_shuffle hw,e])),
    shuffleSum_add, shuffleSum_mul_left]
  rfl

/-- Strip off a base-path edge (`x`). The term where an
inserted edge wins vanishes by hypothesis. -/
lemma strip {z} (hz : Near t z) (e : x + (u.sum + v.sum) = z)
    (hu : Small t u)
    (bad : ∀ u, Small t u → ∀ i, i ≤ 1 → S t (res i P) u (x::v) = 0) :
    S t P u (x::v) = S t (res 0 P) u v + (z+t) * S t (res 1 P) u v := by
  rw [← sum_eval_near hz e, S]
  cases u with
  | nil => simp
  | cons y u =>
    have e' : y + (u.sum + (x::v).sum) = z := by
      rw [← e, List.sum_cons, List.sum_cons]
      abel
    have h := bad u (small_cons.1 hu).2
    rw [shuffleSum_cons_cons, sum_eval_near hz e', h 0 (by decide), h 1 le_rfl]
    simp

lemma Shallow.vanish (h : Shallow m P) (hu : Small t u) (hv : Safe t m v) :
    S t P u v = 0 := by
  induction m generalizing P u v with
  | zero =>
    rw [h.eq_zero (by simp), S]
    simp only [map_zero, shuffleSum_zero]
  | succ m ih =>
    cases v with
    | nil => contradiction
    | cons x v =>
      have hz := hv.1.add hu.sum
      rw [strip hz (by abel) hu,
          ih (h.residual (by decide)) hu hv.2, ih (h.residual le_rfl) hu hv.2]
      · simp
      · exact fun _ h' i hi => ih (h.residual hi) h' (hv.mono (by omega))

/-- On reaching the maximum depth, propagate the path hypothesis to
binary residuals. -/
lemma Dry.residual (h : Dry (m+1) P) (hs : Shallow (m+2) P) {i} (hi : i ≤ 1) :
    Dry m (res i P) := by
  intro t ht u v hu hv he
  have key (z) (hz : Near t z) :
      S t (res 0 P) u v + (z+t) * S t (res 1 P) u v = 0 := by
    let x := z + (u.sum + v.sum)
    have e : x + (u.sum + v.sum) = z := by simp [x]
    have safe : Safe t (m+1) (x::v) :=
      ⟨by simpa [x,add_assoc] using hz.add hu.sum, hv⟩
    rw [← strip hz e hu (fun _ h' _ hlt => (hs.residual hlt).vanish h' safe)]
    apply h t ht u _ hu safe
    intro h0
    obtain ⟨rfl,g⟩ := he h0
    exact ⟨rfl, small_cons.2 ⟨(near_one.1 hz).add (hu.sum.add g.sum),g⟩⟩
  have g := key 1 (Or.inl rfl)
  have f := key (1+t) (Or.inr rfl)
  simp at f
  rw [add_mul, one_mul, ← add_assoc, f, zero_add] at g
  have h1 := (mul_eq_zero.1 g).resolve_left ht
  rw [h1,add_zero] at f
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact f
  · exact h1

end Shores

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
