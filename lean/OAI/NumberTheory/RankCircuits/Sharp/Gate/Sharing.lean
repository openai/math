module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Shares

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real

namespace Token

variable {t : ℝ} {k : ℕ}

/-- A small net in log center space. -/
lemma centers (ht : 32 ≤ t) (hk : 1 ≤ k) :
    ∃ s : Finset ℝ, s.card ≤ exp (20*(t + log k)) ∧
      (∀ a ∈ s, Center k a) ∧
      ∀ a, Center k a → ∃ a' ∈ s, |a' - a| ≤ 0.001 * radius t k := by
  classical
  let d := 0.001 * radius t k
  let h := (2 + 10^5/k : ℝ)
  let b (i : ℕ) := log k - h + i*d
  have d0 : 0 < d := by cash [radius_pos t hk] unfold [d]
  have h0 : 0 < h := by cash unfold [h]
  refine ⟨(Finset.range (⌊2*h/d⌋₊ + 1)).image b, ?_, ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_range]
    have : h ≤ 10^6 := by cash unfold [h]
    have q : 2*h/d ≤ exp (20*(t + log k))/2 := by lcash unfold [d,radius]
    have : 2 ≤ exp (20*(t + log k)) := by lcash
    cash
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range] at hi
    change |_ - _| ≤ h
    cash unfold [b]
  · intro a ha
    change |_ - _| ≤ h at ha
    let i := ⌊(a - log k + h)/d⌋₊
    have e : i ≤ ⌊2*h/d⌋₊ := Nat.floor_mono (by cash)
    refine ⟨b i, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)), ?_⟩
    change _ ≤ d
    cash only [ha,d0] unfold [b,i]

variable {K : Type} [Field K] {G : Game K}

/-- All node requests in an initial segment k < n. -/
def Through (P : G.Scope → ℕ → ℝ → Prop) (n : ℕ) (U : G.Scope) :=
  ∀ k < n, 1 ≤ k → ∀ a, Center k a → P U k a

open Game

/-- Goal with overlap: produce P for all centers within tolerance. -/
theorem share (ht : 32 ≤ t)
    (P : G.Scope → ℕ → ℝ → Prop)
    (mono : ∀ U V, V ⊆ U → ∀ k a, P U k a → P V k a)
    (step : ∀ k, 1 ≤ k → ∀ a, Center k a → ∀ U, Through P k U →
      G.Get (precision t k) (fun V => V ⊆ U →
        ∀ b, |a-b| ≤ 0.001 * radius t k → P V k b))
    (n : ℕ) (hn : 1 ≤ n) :
    G.Get t (Through P n) := by
  suffices h : G.Win (exp (-t) * (1-1/n)) (Through P n) from
    h.weaken (by cash [exp_pos (-t)])
  induction n, hn using Nat.le_induction with
  | base => exact Win.pure (by simp) (fun _ k h g => by omega)

  | succ k hk ih =>
    obtain ⟨s,small,c,cover⟩ := centers ht hk
    let g := 10 * (t + log k)
    have e : exp (-g) ≤ exp (-t)/(k*(k+1 : ℝ)) := by
      have : (k:ℝ)+1 ≤ 2*k := by cash
      lcash unfold [g]
    refine ih.bind (b := exp (-g)) ?_ ?_
    · refine (add_le_add le_rfl e).trans (le_of_eq ?_)
      push_cast
      have hk0 : 0 < (k:ℝ) := by cash
      field_simp
      ring
    intro U h
    refine (Get.batchOn (fun a ha => step k hk a (c a ha) U h)
      g (by lcash unfold [g,precision])).win.map ?_
    intro V f sub j hj pos b hb
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt|rfl
    · exact mono _ _ sub _ _ (h _ lt pos _ hb)
    · obtain ⟨a,ha,e'⟩ := cover b hb
      exact f a ha sub b e'

end Token
end OAI.NumberTheory.RankCircuits.Sharp
