module

public import OAI.NumberTheory.Langlands.Hyper.Flags.Total
public import OAI.NumberTheory.Langlands.Hyper.HyperSplit
import OAI.NumberTheory.Langlands.Hyper.Flags.Horizontal

/-!
# The support lemma

For finitely many vertices, eliminate the highest simplicial degree of
a cocycle at each step. Then exhaust, choosing coherent primitives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper.Flags

variable {k : Type} [Field k] [CharZero k] {B Q : Type*}
  [Ring B] [Algebra k B] [AddCommGroup Q] [Module k Q]
  {b : DGA k B} {g : Grade k Q}

variable (r : ℕ → Attach b g) (hb : b.From 0) (hg : g.From 1)
  {U V : Set ℕ} {m : ℤ} {f : Cochain (W b g)}

def TopLength (U : Set ℕ) (p : ℤ) (f : Cochain (W b g)) : Prop :=
  ∀ s, Cell U s → p < len s → f s = 0

include hb hg

lemma eliminate {J : Face} (bd : m < 2 * (J.card:ℤ) - 1)
    (hf : Total J m f) (z : Closed r J f)
    {p} (hi : TopLength J p f) :
    ∃ v, Total J (m-1) v ∧ TopLength J (p-1) (f - D r v) := by
  have row : Row J p (m+1-p) f := fun s hs l => by rw [← l]; exact hf s hs
  obtain ⟨w, rw', ew⟩ := horizontal hb hg (by omega) row (fun s hs l => by
    have h := z s hs
    rw [D, hi s hs (by omega), map_zero, smul_zero, add_zero] at h
    exact h)
  let v := fun s => if len s = p-1 then w s else 0
  refine ⟨v, fun s hs => ?_, fun s hs l => ?_⟩
  · dsimp only [v]
    split
    · next e =>
        rw [show m-1+1-len s = m+1-p by omega]
        exact rw' s hs e
    · exact .zero
  · have vs : v s = 0 := ite_eq_right (by omega)
    rw [Pi.sub_apply, D, vs, map_zero, smul_zero, add_zero]
    by_cases e : len s = p
    · have : δ v s = δ w s := δ_congr fun _ _ _ => ite_eq_left (by omega)
      rw [this, ew s hs e, sub_self]
    · have : δ v s = 0 := δ_vanish fun _ _ _ => ite_eq_right (by omega)
      rw [this, sub_zero, hi s hs (by omega)]

theorem finite_exact {J : Face} (bd : m < 2 * (J.card:ℤ) - 1) :
    Exact r J m := by
  intro f hf z
  have hi : TopLength J (↑(J.card+1 : ℕ) - 1) f :=
    fun _ hs _ => by have := On.length hs; omega
  generalize J.card+1 = n at hi
  induction n generalizing f with
  | zero =>
    exact ⟨0, .zero, fun s hs => by
      rw [D_zero, hi s hs (by have := len_nonneg s; omega)]
      rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_sub_cancel_right] at hi
    obtain ⟨v, hv, hi'⟩ := eliminate r hb hg bd hf z hi
    have h := hv.diff r
    rw [sub_add_cancel] at h
    obtain ⟨w, hw, eq⟩ := ih _ (hf.sub h)
      (fun s hs => by rw [D_sub, D_D, sub_zero, z s hs]) hi'
    exact ⟨_, hw.add hv, fun s hs => by rw [D_add, Pi.add_apply, eq s hs,
      Pi.sub_apply, sub_add_cancel]⟩

omit hb hg

variable {r}

lemma Primitive.extend {v} (hv : Primitive r U m f v)
    (le : U ⊆ V) (hf : Total V m f) (z : Closed r V f)
    (h : Exact r U (m-1)) (h' : Exact r V m) :
    ∃ w, Primitive r V m f w ∧ ∀ s, Cell U s → w s = v s := by
  obtain ⟨w, hw, ew⟩ := h' f hf z
  obtain ⟨u, hu, eu⟩ := h _ ((hw.restr le).sub hv.1) (fun s hs => by
    rw [D_sub, Pi.sub_apply, ew s (hs.mono le), hv.2 s hs, sub_self])
  obtain ⟨a, ha, ea⟩ := hu.extend V
  have ht := ha.diff r
  rw [sub_add_cancel] at ht
  refine ⟨_, ⟨hw.sub ht, fun s hs => by rw [D_sub, D_D, sub_zero, ew s hs]⟩,
    fun s hs => ?_⟩
  rw [Pi.sub_apply, D_local r hs ea, eu s hs, Pi.sub_apply, sub_sub_cancel]

lemma exhaust (A : ℕ → Set ℕ) (mono : Monotone A)
    (cover : ∀ s, Cell Set.univ s → ∃ n, Cell (A n) s)
    (h : ∀ n, Exact r (A n) (m-1)) (h' : ∀ n, Exact r (A n) m) :
    Exact r Set.univ m := by
  classical
  intro f hf z
  have ht n := hf.restr (Set.subset_univ (A n))
  have hz n : Closed r (A n) f := fun s hs => z s (hs.mono (Set.subset_univ _))
  let P n := {v // Primitive r (A n) m f v}
  obtain ⟨v, hv⟩ := h' 0 _ (ht 0) (hz 0)
  have step n (u : P n) : ∃ w : P (n+1), ∀ s, Cell (A n) s → w.val s = u.val s := by
    obtain ⟨w, hw, ew⟩ :=
      u.property.extend (mono (Nat.le_succ n)) (ht _) (hz _) (h _) (h' _)
    exact ⟨⟨w, hw⟩, ew⟩
  let u : ∀ n, P n := Nat.rec ⟨v, hv⟩ (fun n w => (step n w).choose)
  have agree (s) (i j) (le : i ≤ j) (hs : Cell (A i) s) :
      (u j).val s = (u i).val s := by
    induction j, le using Nat.le_induction with
    | base => rfl
    | succ j le ih =>
      exact ((step j (u j)).choose_spec s (hs.mono (mono le))).trans ih
  let w := fun s => if hs : Cell Set.univ s then (u (cover s hs).choose).val s else 0
  have ew (i s) (hs : Cell (A i) s) : w s = (u i).val s := by
    have hs' := hs.mono (Set.subset_univ _)
    rw [show w s = (u (cover s hs').choose).val s from dite_eq_left hs']
    rcases le_total i (cover s hs').choose with le|le
    · exact agree _ _ _ le hs
    · exact (agree _ _ _ le (cover s hs').choose_spec).symm
  refine ⟨w, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn⟩ := cover s hs
    rw [ew n s hn]
    exact (u n).property.1 s hn
  · obtain ⟨n, hn⟩ := cover s hs
    rw [D_local r hn (ew n)]
    exact (u n).property.2 s hn

variable (r)
include hb hg

theorem infinite_exact (m : ℤ) : Exact r Set.univ m := by
  let A (n : ℕ) := Finset.range (m.toNat + n + 1)
  have bd n : m < 2 * ((A n).card:ℤ) - 1 := by
    simp only [A, Finset.card_range]
    omega
  refine exhaust (fun n => ↑(A n)) (fun _ _ le => Finset.range_mono (by omega))
    (fun s hs => ?_) (fun n => finite_exact r hb hg (by have := bd n; omega))
    (fun n => finite_exact r hb hg (bd n))
  refine ⟨(carrier s).sup id, { hs with sub := fun i hi => Finset.mem_range.mpr ?_ }⟩
  have : i ≤ (carrier s).sup id := Finset.le_sup (f := id) hi
  omega

/-- col:support, finite form (also `finite_exact` + `Exact.graded`). -/
theorem finite_support (J : Face) (m : ℤ) :
    (m ≤ 2 * (J.card:ℤ) - 1 → Mono r J m) ∧
    (m < 2 * (J.card:ℤ) - 1 → Epi r J m) :=
  ⟨fun _ => mono_of_exact (finite_exact r hb hg (by omega)),
    fun lt => (finite_exact r hb hg lt).epi⟩

/-- col:support, countably infinite form (also `infinite_exact` + `Exact.graded`). -/
theorem infinite_support (m : ℤ) :
    Mono r Set.univ m ∧ Epi r Set.univ m :=
  ⟨mono_of_exact (infinite_exact r hb hg _), (infinite_exact r hb hg m).epi⟩

end OAI.NumberTheory.Langlands.Hyper.Flags
