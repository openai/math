module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Tally
public import Mathlib.Analysis.Complex.Basic

/-!
# Recovering embedding-by-embedding profiles

Depart slightly from P8. Work over a field containing the
chosen imaginary quadratic. Its orientations give a two-coloring of
embeddings, flipped under any conjugation. By HT balance we can match the
labels, uniformly over the embeddings, to slots. Each slot is then a balanced
line label. Twist by each inverse slot line before inducing; this tests the
dot product of the actual automorphic angles with the predicted HT angles.
Also test with the endomorphism representation. By variance zero the
profiles agreed separately at each embedding. This file: combinatorics.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

lemma slots_exist {α : Type} (m : Multiset α) (d : ℕ) (h : m.card = d) :
    ∃ f : Fin d → α, ∑ i, ({f i} : Multiset α) = m := by
  induction m using Multiset.induction generalizing d with
  | empty =>
    subst d
    exact ⟨fun i => Fin.elim0 i, by simp⟩
  | @cons a m ih =>
    rw [Multiset.card_cons] at h
    subst d
    obtain ⟨f,hf⟩ := ih _ rfl
    refine ⟨Fin.cons a f, ?_⟩
    simp [Fin.sum_univ_succ, hf]


lemma map_sum_slots {α β I : Type*} (S : Finset I) (m : I → Multiset α) (f : α → β) :
    (∑ i ∈ S, m i).map f = ∑ i ∈ S, (m i).map f := by
  let hom : Multiset α →+ Multiset β := ⟨⟨Multiset.map f, by simp⟩, by simp⟩
  exact map_sum hom _ _

lemma balanced_slots {F A : Type} [Field F] [Field A]
    {w : ℤ} {d : ℕ} {m : (F →+* A) → Multiset ℤ} (shade : (F →+* A) → Bool)
    (hd : ∀ τ, (m τ).card = d)
    (hc : ∀ (ι : A →+* ℂ) (τ υ : F →+* A),
      (∀ x, ι (υ x) = star (ι (τ x))) →
      shade υ = !(shade τ) ∧ m υ = (m τ).map (w - ·)) :
    ∃ k : Fin d → (F →+* A) → ℤ, (∀ i (ι : A →+* ℂ) (τ υ : F →+* A),
      (∀ x, ι (υ x) = star (ι (τ x))) → k i τ + k i υ = w) ∧
      ∀ τ, m τ = ∑ i, ({k i τ} : Multiset ℤ) := by
  let sign τ (a : ℤ) := if shade τ then w - a else a
  let j τ : {m : Multiset ℤ // m.card = d} :=
    ⟨(m τ).map (sign τ), by simp [hd]⟩
  choose s hs using (fun x : {m : Multiset ℤ // m.card = d} => slots_exist x.val d x.property)
  refine ⟨fun i τ => sign τ (s (j τ) i), ?_, ?_⟩
  · intro i ι τ υ h
    obtain ⟨hg, hm⟩ := hc ι τ υ h
    have e : j υ = j τ := by
      apply Subtype.ext
      dsimp only [j]
      rw [hm, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro x _
      cases he : shade τ <;> simp [sign, hg, he]
    dsimp only
    rw [e]
    cases he : shade τ <;> simp [sign, hg, he]
  · intro τ
    have E : sign τ ∘ sign τ = id := by ext a; cases he : shade τ <;> simp [he, sign]
    have h := hs (j τ)
    apply_fun Multiset.map (sign τ) at h
    rw [map_sum_slots] at h
    change _ = ((m τ).map (sign τ)).map (sign τ) at h
    rw [Multiset.map_map, E] at h
    simpa using h.symm

namespace Slot

open Classical

variable {α : Type}

def dot (m n : Multiset α) : ℤ :=
  tally m (fun a => tally n fun b => if a = b then 1 else 0)

lemma dot_eq {m n : Multiset α} (s : Finset α)
    (h : ∀ a ∈ m, a ∈ s) :
    dot m n = ∑ a : s, (m.count a.val : ℤ) * n.count a.val := by
  rw [dot, tally_eq_sum m _ (Subtype.val_injective (p := (· ∈ s)))
    (fun a ha => ⟨⟨a, h _ ha⟩, rfl⟩)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : tally n (fun b => if i.val = b then 1 else 0) = (n.count i.val : ℤ) := by
    simpa [eq_comm] using tally_indicator n (fun _ => (1 : ℤ)) i
  rw [he, nsmul_eq_mul]

lemma dot_cost (m n : Multiset α) :
    0 ≤ dot m m + dot n n - 2 * dot m n ∧
    (dot m m + dot n n - 2 * dot m n = 0 → m = n) := by
  let s := (m+n).toFinset
  have hm a (ha : a ∈ m) : a ∈ s := by simp [s, ha]
  have hn a (ha : a ∈ n) : a ∈ s := by simp [s, ha]
  have e : dot m m + dot n n - 2 * dot m n =
      ∑ a : s, ((m.count a.val : ℤ) - n.count a.val)^2 := by
    rw [dot_eq s hm, dot_eq s hn, dot_eq s hm,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [e]
  refine ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _), fun hz => Multiset.ext.mpr fun a => ?_⟩
  by_cases ha : a ∈ s
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz
      ⟨a,ha⟩ (Finset.mem_univ _)
    simpa [sub_eq_zero] using this
  · rw [Multiset.count_eq_zero.mpr (mt (hm a) ha), Multiset.count_eq_zero.mpr (mt (hn a) ha)]

variable [AddCommGroup α]

def diff (m n : Multiset α) : Multiset α :=
  m.bind (fun a => n.map fun b => a + -b)

lemma dot_diff (m n : Multiset α) :
    dot m n = tally (diff m n) (fun x => if x = 0 then 1 else 0) := by
  simp [diff, tally_bind, dot, ← sub_eq_add_neg, sub_eq_zero]

variable {I T : Type} [Fintype I] [Fintype T]

omit [AddCommGroup α] in
lemma dot_slots (m : Multiset α) (k : I → α) :
    dot m (∑ i, ({k i} : Multiset α)) =
      ∑ i, dot m {k i} := by
  simp_rw [dot, tally_sum_left]
  rw [tally_sum]

lemma variance {A B : T → Multiset α} {k : I → T → α}
    (h : ∀ τ, B τ = ∑ i, ({k i τ} : Multiset α))
    (hslot : ∀ i, ∑ τ, diff (A τ) {k i τ} = ∑ τ, diff (B τ) {k i τ})
    (hsq : ∑ τ, diff (A τ) (A τ) = ∑ τ, diff (B τ) (B τ))
    (τ : T) : A τ = B τ := by
  have hAA : ∑ τ, dot (A τ) (A τ) = ∑ τ, dot (B τ) (B τ) := by
    simp_rw [dot_diff]
    rw [← tally_sum_left, ← tally_sum_left, hsq]
  have expand (D : T → Multiset α) :
      ∑ τ, dot (D τ) (B τ) = ∑ i, ∑ τ, dot (D τ) {k i τ} := by
    simp_rw [h, dot_slots]
    rw [Finset.sum_comm]
  have hAB : ∑ τ, dot (A τ) (B τ) = ∑ τ, dot (B τ) (B τ) := by
    rw [expand A, expand B]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [dot_diff]
    rw [← tally_sum_left, ← tally_sum_left, hslot]
  apply (dot_cost _ _).2
  refine (Finset.sum_eq_zero_iff_of_nonneg
    (fun τ _ => (dot_cost (A τ) (B τ)).1)).mp ?_ τ (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hAA, hAB, two_mul, sub_self]

end Slot
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
