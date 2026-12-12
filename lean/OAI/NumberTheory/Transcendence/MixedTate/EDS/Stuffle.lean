module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Defs

/-!
# Stuffle sums and the harmonic constraint
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Curves

variable {u v w : List ℕ}

@[elab_as_elim]
lemma stuffle_induction {motive : List ℕ → List ℕ → Prop}
    (left : ∀ v, motive [] v)
    (right : ∀ u, motive u [])
    (cons : ∀ i j u v, motive u (j::v) → motive (i::u) v → motive u v → motive (i::u) (j::v))
    (u v) : motive u v := by
  induction u generalizing v with
  | nil => exact left _
  | cons i u hu =>
    induction v with
    | nil => exact right _
    | cons j v hv => exact cons _ _ _ _ (hu _) hv (hu _)

lemma stuffle_length (h : w ∈ stuffle u v) :
    (spell w).length = (spell u).length + (spell v).length := by
  induction u, v using stuffle_induction generalizing w with
  | left => simp_all
  | right => simp_all
  | cons i j u v h1 h2 h3 =>
    simp only [stuffle_cons_cons, List.mem_append, List.mem_map] at h
    rcases h with ((⟨_, h, rfl⟩|⟨_, h, rfl⟩)|⟨_, h, rfl⟩)
    · simp [h1 h]; omega
    · simp [h2 h]; omega
    · simp [h3 h]; omega

lemma stuffle_ne_nil (hu : u ≠ []) (h : w ∈ stuffle u v) : w ≠ [] := by
  rintro rfl
  simpa [hu] using (stuffle_length h).symm

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

def ss (f : List ℕ → M) (u v : List ℕ) :=
  ((stuffle u v).map f).sum

variable (f g : List ℕ → M)

@[simp] lemma ss_nil_left (v) : ss f [] v = f v := by simp [ss]
@[simp] lemma ss_nil_right (u) : ss f u [] = f u := by simp [ss]

lemma ss_cons (i j u v) :
    ss f (i::u) (j::v) =
      ss (fun w => f (i::w)) u (j::v) +
      ss (fun w => f (j::w)) (i::u) v +
      ss (fun w => f ((i+j+1)::w)) u v := by
  simp [ss, stuffle_cons_cons, add_assoc, Function.comp_def]

lemma ss_zero (h : ∀ w ∈ stuffle u v, f w = 0) : ss f u v = 0 :=
  (congrArg List.sum (List.map_congr_left h)).trans List.sum_map_zero

lemma ss_congr {f g : List ℕ → M} (h : ∀ w ∈ stuffle u v, f w = g w) :
    ss f u v = ss g u v :=
  congrArg List.sum (List.map_congr_left h)

lemma ss_add (u v) :
    ss (fun w => f w + g w) u v = ss f u v + ss g u v :=
  List.sum_map_add

lemma map_ss {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (h : F) (u v) :
    h (ss f u v) = ss (fun w => h (f w)) u v := by
  simp [ss, map_list_sum, Function.comp_def]

lemma ss_assoc (u v w) :
    ss (fun x => ss f x w) u v = ss (ss f u) v w := by
  induction u generalizing f v w with
  | nil => simp [show ss f [] = f by ext; simp]
  | cons i u hu =>
    induction v generalizing f w with
    | nil => simp
    | cons j v hv =>
      induction w generalizing f with
      | nil => simp
      | cons k w hw =>
        have hi := hu (fun z => f (i :: z)) (j::v) (k::w)
        have hk := hw (fun z => f (k :: z))
        rw [ss_cons _ j k] at hi
        rw [ss_cons _ i j] at hk
        rw [ss_cons, ss_cons _ j k]
        simp only [ss_cons, ss_add]
        rw [hi, ← hk]
        simp only [hu, hv]
        ac_rfl

def Pure (u : List ℕ) := ∀ i ∈ u, i = 0

lemma supported_pure (h : ∀ u i v, i ≠ 0 → ss f u (i::v) = 0)
    (hv : ¬Pure v) : f v = 0 := by
  induction v generalizing f with
  | nil => simp [Pure] at hv
  | cons i v ih =>
    have head (i v) (hi : i ≠ 0) : f (i::v) = 0 := by simpa using h [] i v hi
    by_cases hi : i = 0
    · subst i
      refine ih (fun w => f (0::w)) (fun u i v hi => ?_) (by simpa [Pure] using hv)
      rw [← h (0::u) i v hi, ss_cons]
      have zero i (hi : i ≠ 0) (l r) : ss (fun w => f (i::w)) l r = 0 :=
        ss_zero _ (fun _ _ => head _ _ hi)
      rw [zero i hi, zero (0+i+1) (by simp), add_zero, add_zero]
    · exact head _ _ hi

def Harmonic : Prop :=
  ∀ u v, u ≠ [] → v ≠ [] → Conv v → ss f u v = 0

variable {f}

lemma Harmonic.extended (h : Harmonic f) (hu : u ≠ []) (hv : ¬Pure v) :
    ss f u v = 0 := by
  refine supported_pure (ss f u) ?_ hv
  intro y i w hi
  rw [← ss_assoc]
  exact ss_zero _ (fun x hx => h _ _ (stuffle_ne_nil hu hx) (by simp) (by simpa))

def Binary (u : List ℕ) := ∀ i ∈ u, i ≤ 1

lemma Pure.binary (h : Pure u) : Binary u :=
  fun i hi => by simp [h i hi]

@[simp] lemma pure_cons {i} : Pure (i::u) ↔ i = 0 ∧ Pure u := by simp [Pure]

@[simp] lemma binary_cons {i} : Binary (i::u) ↔ i ≤ 1 ∧ Binary u := by simp [Binary]

lemma pure_stuffle (h : w ∈ stuffle u v) (hu : Pure u) (hv : Pure v) : Binary w := by
  induction u, v using stuffle_induction generalizing w with
  | left => simp at h; exact h.symm ▸ hv.binary
  | right => simp at h; exact h.symm ▸ hu.binary
  | cons i j u v h1 h2 h3 =>
    obtain ⟨rfl, hu'⟩ := pure_cons.1 hu
    obtain ⟨rfl, hv'⟩ := pure_cons.1 hv
    simp only [stuffle_cons_cons, List.mem_append, List.mem_map] at h
    rcases h with ((⟨_, h, rfl⟩|⟨_, h, rfl⟩)|⟨_, h, rfl⟩)
    · simp [h1 h hu' hv]
    · simp [h2 h hu hv']
    · simp [h3 h hu' hv']

lemma Harmonic.all (h : Harmonic f) (hb : ∀ w, Binary w → f w = 0)
    (hu : u ≠ []) (hpu : Pure u) : ss f u v = 0 := by
  by_cases hv : Pure v
  · exact ss_zero _ (fun w hw => hb w (pure_stuffle hw hpu hv))
  · exact h.extended hu hv

lemma ss_mul_left {R : Type*} [Semiring R] (a : R) (f : List ℕ → R) (u v) :
    ss (fun w => a * f w) u v = a * ss f u v :=
  List.sum_map_mul_left _ _ _

end OAI.NumberTheory.Transcendence.MixedTate.EDS
