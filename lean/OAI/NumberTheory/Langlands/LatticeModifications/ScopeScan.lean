module

public import OAI.NumberTheory.Langlands.PressureBook
import Mathlib.Tactic.Linarith

/-!
# Reading clearance on every clopen

Suppose scalar functions (e.g., raw quantile tests) can detect clearance on
each of finitely many regions at once, with arbitrary accuracy. Pass to
a finer ultrafilter and realize all these tests simultaneously.

There is a filter of quality tests to impose on this realization (e.g.
through arbitrary fixed compact ranges or prescribed quantile parameters).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Set

variable {I : Type*}

structure ScopeScan (S Q : I → Type*) where
  value : (i : I) → Q i → S i → ℝ
  test : Filter (Σ i, Q i)

namespace ScopeScan

variable {U : UFrame I} {S Q : I → Type*}

def High (r : ScopeScan S Q) (v : Σ i, Q i) (s : Set (Σ i, S i)) (c : ℝ) :=
  ∀ y, ⟨v.1, y⟩ ∈ s → c ≤ r.value v.1 v.2 y

variable {A : Type*} [Preorder A]

structure Reads (r : ScopeScan S Q) (P : Surface (U.Sky S) A) (a : A)
    (D : Set (U.Sky S)) (H : ℝ) (V : UFrame (Σ i, Q i)) : Prop where
  proj : Tendsto Sigma.fst V.f U.f
  test : V.f ≤ r.test
  law : ∀ {s : Set (Σ i, S i)}, U.sees s ⊆ D → ∀ {c : ℝ}, c ≤ H →
    (P.Covers a (U.sees s) (fun _ => c) ↔ ∀ b < c, ∀ᶠ v in V.f, r.High v s b)

variable {r : ScopeScan S Q} {P : Surface (U.Sky S) A} {a : A}
    {D : Set (U.Sky S)} {H : ℝ} {V : UFrame (Σ i, Q i)}

lemma Reads.low (hr : r.Reads P a D H V)
    {s : Set (Σ i, S i)} (hs : U.sees s ⊆ D) {c : ℝ} (hc : c ≤ H)
    (fail : ¬ P.Covers a (U.sees s) (fun _ => c)) :
    ∃ b < c, ∀ᶠ v in V.f, ∃ y, ⟨v.1, y⟩ ∈ s ∧ r.value v.1 v.2 y < b := by
  rw [hr.law hs hc] at fail
  obtain ⟨b, hb⟩ := not_forall.mp fail
  obtain ⟨h, hn⟩ := Classical.not_imp.mp hb
  rw [← Ultrafilter.eventually_not] at hn
  simp only [High, not_forall, not_le, exists_prop] at hn
  exact ⟨_, h, hn⟩

lemma High.down {v : Σ i, Q i} {s : Set (Σ i, S i)} {b c : ℝ}
    (h : r.High v s c) (l : b ≤ c) : r.High v s b :=
  fun y hy => l.trans (h y hy)

/-- The finite realization hypothesis. -/
def CanTest (r : ScopeScan S Q) (P : Surface (U.Sky S) A) (a : A)
    (D : Set (U.Sky S)) (H : ℝ) : Prop :=
  ∀ pos neg : Finset (Set (Σ i, S i) × ℝ),
    (∀ z ∈ pos, U.sees z.1 ⊆ D ∧ z.2 ∈ Icc 0 H ∧ P.Covers a (U.sees z.1) (fun _ => z.2)) →

    (∀ z ∈ neg, U.sees z.1 ⊆ D ∧ z.2 ∈ Icc 0 H ∧ ¬ P.Covers a (U.sees z.1) (fun _ => z.2)) →
    ∀ m ∈ r.test, ∀ ε, 0 < ε → ∀ᶠ i in U.f, ∃ q : Q i,
      ⟨i, q⟩ ∈ m ∧ (∀ z ∈ pos, r.High ⟨i, q⟩ z.1 (z.2 - ε)) ∧
      ∀ z ∈ neg, ¬ r.High ⟨i, q⟩ z.1 (z.2 + ε)

private lemma find_refinement {J : Type*} (Z : J → Set (Σ i, Q i)) [Nonempty J]
    (dir : Directed (· ⊇ ·) Z)
    (possible : ∀ j, ∀ m ∈ r.test, ∀ᶠ i in U.f, ∃ q, ⟨i, q⟩ ∈ m ∩ Z j) :
    ∃ V : UFrame (Σ i, Q i),
      Tendsto Sigma.fst V.f U.f ∧ V.f ≤ r.test ∧ ∀ j, Z j ∈ V.f := by
  let F (j : J) := comap Sigma.fst U.f ⊓ (r.test ⊓ 𝓟 (Z j))
  have hf : ∀ j, (F j).NeBot := by
    intro j
    rw [neBot_iff, Ne, ← empty_mem_iff_bot]
    intro bad
    obtain ⟨_, ⟨_, hm, p⟩, _, h, t⟩ := mem_inf_iff_superset.mp bad
    obtain ⟨_, h, _, w, s⟩ := mem_inf_iff_superset.mp h
    obtain ⟨i, hi, q, hq, hq'⟩ := ((eventually_mem_set.mpr hm).and (possible j _ h)).exists
    exact @t ⟨i, q⟩ ⟨p (mem_preimage.mpr hi), s ⟨hq, w hq'⟩⟩

  obtain ⟨j⟩ := ‹Nonempty J›
  have := hf j
  have := (F j).nonempty_of_neBot
  have : (⨅ i, F i).NeBot := iInf_neBot_of_directed (by
    intro i j
    obtain ⟨k, r, s⟩ := dir i j
    have go (i : J) (h : Z k ⊆ Z i) : F k ≤ F i :=
      inf_le_inf le_rfl (inf_le_inf le_rfl (principal_mono.mpr h))
    exact ⟨k, go i r, go j s⟩) hf
  let V : UFrame _ := ⟨Ultrafilter.of (⨅ i, F i)⟩
  have go (i : J) : Tendsto Sigma.fst V.f U.f ∧ V.f ≤ r.test ∧ Z i ∈ V.f := by
    rw [tendsto_iff_comap, ← le_principal_iff, ← le_inf_iff, ← le_inf_iff]
    exact (Ultrafilter.of_le _).trans (iInf_le F i)
  exact ⟨V, (go j).1, (go j).2.1, fun i => (go i).2.2⟩

lemma exists_reads (can : r.CanTest P a D H) (hH : 0 ≤ H) :
    ∃ V, r.Reads P a D H V := by
  classical
  let Z := Set (Σ i, S i) × ℝ
  let ok (z : Z) := U.sees z.1 ⊆ D
  let pass (z : Z) := P.Covers a (U.sees z.1) (fun _ => z.2)
  let yes (p : Finset Z) := ∀ z ∈ p, ok z ∧ z.2 ∈ Icc 0 H ∧ pass z
  let no (n : Finset Z) := ∀ z ∈ n, ok z ∧ z.2 ∈ Icc 0 H ∧ ¬ pass z
  let J := {p // yes p} × {n // no n} × {ε : ℝ // 0 < ε}
  have : Nonempty J := ⟨⟨⟨∅, by simp [yes]⟩, ⟨∅, by simp [no]⟩, 1, one_pos⟩⟩
  let z : J → Set (Σ i, Q i)
    | (⟨p, _⟩, ⟨n, _⟩, ⟨ε, _⟩) =>
      {v | (∀ z ∈ p, r.High v z.1 (z.2-ε)) ∧ ∀ z ∈ n, ¬ r.High v z.1 (z.2+ε)}

  have dz : Directed (· ⊇ ·) z := by
    have sub (i j : J) (l : i.1.val ⊆ j.1.val) (r : i.2.1.val ⊆ j.2.1.val)
        (h : j.2.2.val ≤ i.2.2.val) : z i ⊇ z j := by
      rintro v ⟨p, n⟩
      exact ⟨fun x e => (p x (l e)).down (sub_le_sub le_rfl h),
        fun x e h' => n x (r e) (h'.down (add_le_add le_rfl h))⟩
    rintro ⟨⟨p, a⟩, ⟨n, b⟩, ε, e⟩ ⟨⟨q, c⟩, ⟨m, d⟩, δ, g⟩
    let k : J := ⟨⟨p ∪ q, fun x h => (Finset.mem_union.mp h).elim (a x) (c x)⟩,
      ⟨n ∪ m, fun x h => (Finset.mem_union.mp h).elim (b x) (d x)⟩,
      min ε δ, lt_min e g⟩
    exact ⟨k,
      sub ⟨⟨p, a⟩, ⟨n, b⟩, ε, e⟩ k Finset.subset_union_left Finset.subset_union_left (min_le_left ..),
      sub ⟨⟨q, c⟩, ⟨m, d⟩, δ, g⟩ k Finset.subset_union_right Finset.subset_union_right (min_le_right ..)⟩
  obtain ⟨V, proj, test, works⟩ :=
    find_refinement (U := U) (r := r) z dz (by
      rintro ⟨⟨p, hp⟩, ⟨n, hn⟩, ε, e⟩ m h
      exact can p n hp hn m h ε e)
  refine ⟨V, proj, test, ?_⟩
  intro s hs c hc
  constructor

  · intro t b hb
    let d := max c 0
    have pd : pass (s, d) := fun _ hx =>
      Surface.bears_max.mpr ⟨t _ hx, P.zero' ..⟩
    have yp : yes {(s, d)} := by
      intro x h; obtain rfl := Finset.mem_singleton.mp h
      exact ⟨hs, ⟨le_max_right .., max_le hc hH⟩, pd⟩
    have bd : b < d := hb.trans_le (le_max_left ..)
    refine mem_of_superset (works
      ⟨⟨_, yp⟩, ⟨∅, by simp [no]⟩, d-b, sub_pos.mpr bd⟩) fun v hv => ?_
    change r.High v s b
    exact (hv.1 _ (Finset.mem_singleton_self _)).down (sub_sub_cancel d b).ge
  · intro t x hx
    apply P.close'
    intro d hd
    rcases le_total d 0 with e | e
    · exact P.bears_free e
    suffices pass (s, d) from this x hx
    by_contra bad
    have np : no {(s, d)} := by
      intro x h; obtain rfl := Finset.mem_singleton.mp h
      exact ⟨hs, ⟨e, hd.le.trans hc⟩, bad⟩
    obtain ⟨b, db, bc⟩ := exists_between hd
    obtain ⟨_, hv, r⟩ := Filter.nonempty_of_mem (inter_mem (works
      ⟨⟨∅, by simp [yes]⟩, ⟨_, np⟩, b-d, sub_pos.mpr db⟩) (t b bc))
    exact hv.2 _ (Finset.mem_singleton_self _) (High.down r (add_sub_cancel _ _).le)

end ScopeScan
end OAI.NumberTheory.Langlands.LatticeModifications
