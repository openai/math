module

public import OAI.NumberTheory.Langlands.PNT.Basic
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows

/-!
# Fuel for search payments

Select a cash value on finitely many contributing places, one comparison at each.
A convenient hypothesis here is exponential growth of total value on moving
payment bands from a prime law. Only qualitative asymptotics are used in this file:
the bands are allowed to be chosen last, after fixing any required small error tolerance
in a single run.
-/

@[expose] public section

noncomputable section

open Real Filter Topology

namespace OAI.NumberTheory.Langlands.Search

variable {V : Type}

/-- Contributing places to a bill. `n` are place weights; `α` the local payment
amplitudes at the contributing places. -/
structure Batch (V : Type) where
  s : Finset V
  α : V → ℝ

def Batch.total (B : Batch V) (n : V → ℝ) : ℝ :=
  ∑ v ∈ B.s, n v * B.α v

def Batch.Pays (B : Batch V) (P : V → ℝ → Prop) : Prop :=
  ∀ v ∈ B.s, 0 ≤ B.α v ∧ P v (B.α v)

/-- Asymptotic supply from bands as the center moves to infinity. -/
def Fuel (n : V → ℝ) (d : ℝ) (P : ℝ → V → ℝ → Prop) : Prop :=
  ∃ B : ℝ → Batch V, (∀ᶠ X in atTop, (B X).Pays (P X)) ∧
    Tendsto (fun X => (B X).total n / exp X) atTop (𝓝 d)

namespace Fuel

variable {n : V → ℝ} {P Q : ℝ → V → ℝ → Prop} {d : ℝ}

lemma mono (h : Fuel n d P) (hle : P ≤ Q) : Fuel n d Q := by
  obtain ⟨B,hb,ht⟩ := h
  exact ⟨B, hb.mono fun _ b v hv => (b v hv).imp_right (hle _ _ _), ht⟩

lemma add {c : ℝ} (hp : Fuel n d P) (hq : Fuel n c Q)
    (h : ∀ X v a b, P X v a → Q X v b → False) :
    Fuel n (d+c) (fun X v a => P X v a ∨ Q X v a) := by
  classical
  obtain ⟨B,hb,hbt⟩ := hp
  obtain ⟨C,hc,hct⟩ := hq
  let D (X : ℝ) : Batch V := ⟨(B X).s ∪ (C X).s,
    fun v => if v ∈ (B X).s then (B X).α v else (C X).α v⟩
  refine ⟨D, ?_, (hbt.add hct).congr' ?_⟩
  · filter_upwards [hb, hc] with X b c v hv
    simp only [D]
    split
    · exact (b _ ‹_›).imp_right Or.inl
    · exact (c _ ((Finset.mem_union.mp hv).resolve_left ‹_›)).imp_right Or.inr
  · filter_upwards [hb, hc] with X b c
    have hdis : Disjoint (B X).s (C X).s :=
      Finset.disjoint_left.mpr fun _ bv cv => h _ _ _ _ (b _ bv).2 (c _ cv).2
    simp only [D, Batch.total, Finset.sum_union hdis, add_div]
    congr 2
    · exact Finset.sum_congr rfl fun _ hv => by rw [ite_eq_left hv]
    · exact Finset.sum_congr rfl fun _ hv => by rw [ite_eq_right (Finset.disjoint_right.mp hdis hv)]

lemma zero : Fuel n 0 P :=
  ⟨fun _ => ⟨∅,0⟩, by simp [Batch.Pays], by simp [Batch.total]⟩

lemma sum {ι : Type*} [Fintype ι] {Q : ι → ℝ → V → ℝ → Prop} {d : ι → ℝ}
    (hq : ∀ i, Fuel n (d i) (Q i))
    (h : ∀ i j X v a b, Q i X v a → Q j X v b → i = j) :
    Fuel n (∑ i, d i) (fun X v a => ∃ i, Q i X v a) := by
  classical
  suffices ∀ s : Finset ι, Fuel n (∑ i ∈ s, d i) (fun X v a => ∃ i ∈ s, Q i X v a) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((hq i).add ih ?_).mono (fun X v a => ?_)
    · rintro X v a b hp ⟨j,hj,hq⟩
      exact hi ((h _ _ _ _ _ _ hp hq).symm ▸ hj)
    · simp only [Finset.mem_insert]
      aesop

lemma cash {c : ℝ} (h : Fuel n d P) (hc : c < d) : ∀ᶠ X in atTop,
    ∃ B : Batch V, B.Pays (P X) ∧ c * exp X ≤ B.total n := by
  obtain ⟨B,hb,ht⟩ := h
  filter_upwards [hb, ht.eventually (le_mem_nhds hc)] with X b x
  exact ⟨_,b,(le_div_iff₀ (exp_pos _)).mp x⟩

open PNT

variable {S : Size V} {r : Rate} {A : Set V}

/-- Payment on a band, subtracting an asymptotically negligible exceptional weight.
The hypothesis lets the caller choose any good subset (e.g. discard failing primes). -/
lemma primes (h : HasPrimeLaw r S (A.indicator n) d)
    {k a b s : ℝ} (hk : 0 ≤ k) (hab : a ≤ b) (G : ℝ → Set V)
    (he : Tendsto (fun X =>
      S.total ((A \ G X).indicator n) (Set.Ico (X+a-s) (X+b-s)) / exp X) atTop (𝓝 0))
    (hp : ∀ᶠ X in atTop, ∀ v ∈ A ∩ G X, s + S.L v - X ∈ Set.Ico a b →
      P X v (k * exp s * S.L v)) :
    Fuel n (k*d * (exp b - exp a)) P := by
  classical
  let I (X : ℝ) := Set.Ico (X+a-s) (X+b-s)
  let B (X : ℝ) : Batch V :=
    ⟨(S.window (I X)).filter (· ∈ A ∩ G X), fun v => k * exp s * S.L v⟩
  refine ⟨B, ?_, ?_⟩
  · filter_upwards [hp] with X h v hv
    obtain ⟨hv,hvg⟩ := Finset.mem_filter.mp hv
    obtain ⟨ha,hb⟩ := (S.mem_window bddAbove_Ico).mp hv
    exact ⟨mul_nonneg (by positivity) (S.L_pos v).le, h _ hvg ⟨by linarith, by linarith⟩⟩
  have hm (X) : (B X).total n = k * exp s *
      (S.total (A.indicator n) (I X) - S.total ((A \ G X).indicator n) (I X)) := by
    simp only [B, Batch.total, Finset.sum_filter, Size.total, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ A <;> by_cases hg : v ∈ G X <;> simp [Set.indicator, hv,hg]
    ring
  have ht := h.total_window (a-s) (b-s) I (by
    intro X
    unfold I
    rw [← add_sub_assoc, ← add_sub_assoc]
    exact .Ico (by linarith))
  have eq : k*d*(exp b - exp a) =
      k * exp s * ((exp (b-s) - exp (a-s)) • d - 0) := by
    simp only [exp_sub,smul_eq_mul]
    field_simp
    ring
  rw [eq]
  refine ((ht.sub he).const_mul _).congr fun X => ?_
  simp only [hm, exp_neg, smul_eq_mul, I]
  ring

lemma primes_all (h : HasPrimeLaw r S (A.indicator n) d)
    {k a b s : ℝ} (hk : 0 ≤ k) (hab : a ≤ b)
    (hp : ∀ᶠ v in cofinite, v ∈ A → ∀ X, s + S.L v - X ∈ Set.Ico a b →
      P X v (k * exp s * S.L v)) :
    Fuel n (k*d * (exp b - exp a)) P := by
  refine primes h (s := s) hk hab (fun _ => Set.univ) ?_ ?_
  · simp [Size.total]
  · have hb := ((mem_cofinite.mp hp).image (fun v => s + S.L v - a)).bddAbove
    obtain ⟨X₀,hX₀⟩ := hb
    filter_upwards [eventually_gt_atTop X₀] with X hX v hv hx
    by_contra hn
    have : s + S.L v - a ≤ X₀ := hX₀ ⟨v, fun hv' => hn (hv' hv.1 X hx), rfl⟩
    linarith [hx.1]

end Fuel
end OAI.NumberTheory.Langlands.Search
