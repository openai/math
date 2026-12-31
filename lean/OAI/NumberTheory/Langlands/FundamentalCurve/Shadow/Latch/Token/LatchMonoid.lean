module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchToken
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProfileMonoid.Interpolate

/-! # Piecing local token spikes -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.Token

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} [W.Laws]

@[expose] public def Spike (W : Wires A k) (C U : Set G.Pt) (s t : ℝ) : Prop :=
  Token W (C.indicator fun _ => s) (U.indicator fun _ => t)

public theorem of_small {C U : Set G.Pt} {s t} (hs : 0 < s) (ht : s < t)
    (small : ∃ δ, 0 < δ ∧ ∀ u v : ℝ, 0 < u → u < v → u ≤ δ → Spike W C U u v) :
    Spike W C U s t := by
  obtain ⟨δ,hδ,p⟩ := small
  obtain ⟨n,hn⟩ := exists_nat_gt (s/δ)
  have h := (div_pos hs hδ).trans hn
  have tok := nsmul (p (s/n) (t/n) (div_pos hs h)
    ((div_lt_div_iff_of_pos_right h).mpr ht)
    ((div_le_iff₀' h).mpr ((div_lt_iff₀ hδ).mp hn).le)) n
  have scale (E : Set G.Pt) (r : ℝ) :
      (n • E.indicator fun _ => r / n) = E.indicator fun _ => r := by
    ext x
    by_cases hx : x ∈ E <;> simp [hx,mul_div_cancel₀ _ h.ne']
  rwa [scale,scale] at tok

private theorem part {C U E : Set G.Pt} {s t}
    (yes : Spike W (C ∩ E) (U ∩ E) s t)
    (no : Spike W (C \ E) (U \ E) s t) :
    Spike W C U s t := by
  have glue (D : Set G.Pt) (f : G.Pt → ℝ) :
      (D ∩ E).indicator f + (D \ E).indicator f = D.indicator f := by
    ext x
    by_cases hx : x ∈ E <;> by_cases hd : x ∈ D <;> simp [hx, hd]
  have h := add yes no
  rwa [glue,glue] at h

public theorem profile {ι : Type*} (E : ι → Set G.Pt)
    (clop : ∀ i, IsClopen (E i)) (cover : ∀ x, ∃ i, x ∈ E i)
    (one : ∀ i {C U : Set G.Pt} {s t}, C ⊆ E i → IsCompact C → IsOpen U → C ⊆ U →
      0 < s → s < t → Spike W C U s t) :
    ProfileMonoid (Token W) := by
  classical
  refine ⟨zero,mono,add,?_⟩
  intro C U s t c op sub hs ht
  obtain ⟨F,hF⟩ := c.elim_finite_subcover E (fun i => (clop i).isOpen)
    (fun x _ => Set.mem_iUnion.mpr (cover x))
  induction F using Finset.induction_on generalizing C U with
  | empty =>
    obtain rfl : C = ∅ := by simpa using hF
    exact zero.mono (fun _ => by simp) (Set.indicator_nonneg (fun _ _ => (hs.trans ht).le))
  | @insert i F _ ih =>
    exact part (one i Set.inter_subset_right (c.inter_right (clop i).isClosed)
      (op.inter (clop i).isOpen) (Set.inter_subset_inter_left _ sub) hs ht)
      (ih (c.diff (clop i).isOpen) (op.sdiff (clop i).isClosed)
        (Set.sdiff_subset_sdiff_left sub) (by
          rw [Finset.set_biUnion_insert] at hF
          exact fun x hx => (hF hx.1).resolve_left hx.2))

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.Token

