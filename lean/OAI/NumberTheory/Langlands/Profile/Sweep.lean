module
public import OAI.NumberTheory.Langlands.Profile.Charge

/-! # Sweeping a residual tranche -/

public section

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup Function Set Filter
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- To increase from one profile to another enough to increase by all
increments localized under small strips, which need only be positive
locally and need not be uniform. -/
lemma climb {L X : Profile G} (lx : L ≤ X) (Q : Profile G → ℝ)
    (h : ∀ u, ∃ S : Profile G, (∃ δ > 0, ∀ᶠ v in 𝓝 u, δ ≤ S v) ∧
      ∀ {A B}, B ≤ S → L ≤ A → A+B ≤ X → Q A ≤ Q (A+B)) :
    Q L ≤ Q X := by
  let good (S : Profile G) := ∀ {A B}, B ≤ S → L ≤ A → A+B ≤ X → Q A ≤ Q (A+B)
  have gz : good 0 := by
    intro A B hb _ _
    rw [le_antisymm hb bot_le,add_zero]
  have ga {S T} (hs : good S) (ht : good T) : good (S+T) := by
    intro A B hb hl hx
    have e : A + (B ⊓ S) + (B - S) = A + B := by
      rw [add_assoc,add_comm (B ⊓ S),sub_add_inf]
    rw [← e] at hx ⊢
    exact (hs inf_le_right hl (le_self_add.trans hx)).trans
      (ht (tsub_le_iff_left.mpr hb) (hl.trans le_self_add) hx)
  have gn {S} (hs : good S) (n : ℕ) : good (n • S) := by
    induction n with
    | zero => rw [zero_smul]; exact gz
    | succ n ih => rw [succ_nsmul]; exact ga ih hs
  have cover : ∃ S, good S ∧ ∀ u ∈ tsupport X, X u ≤ S u := by
    refine X.hasCompactSupport.induction_on (p := fun K =>
      ∃ S, good S ∧ ∀ u ∈ K, X u ≤ S u) ⟨_,gz,by simp⟩ ?_ ?_ ?_
    · rintro s t hs ⟨S,g,k⟩
      exact ⟨S,g,fun _ h => k _ (hs h)⟩
    · rintro s t ⟨S,g,k⟩ ⟨T,f,l⟩
      exact ⟨_,ga g f,fun u hu => hu.elim
        (fun m => le_add_of_le_of_nonneg (k u m) (T.nonneg u))
        (fun m => le_add_of_nonneg_of_le (S.nonneg u) (l u m))⟩
    · intro u _
      obtain ⟨S,⟨δ,p,h⟩,g⟩ := h u
      obtain ⟨C,b⟩ := X.bdd
      obtain ⟨n,hn⟩ := exists_lt_nsmul p C
      refine ⟨{v | δ ≤ S v}, mem_nhdsWithin_of_mem_nhds h, _, gn g n, fun v hv => ?_⟩
      exact ((le_abs_self _).trans (b v)).trans (hn.le.trans (nsmul_le_nsmul_right hv n))
  obtain ⟨S,g,k⟩ := cover
  have hX : X ≤ S := by
    intro u
    by_cases hu : X u = 0
    · simp [hu]
    · exact k u (subset_closure hu)
  have e := add_tsub_cancel_of_le lx
  exact e ▸ (g (tsub_le_self.trans hX) le_rfl e.le)

variable [Group G] [IsTopologicalGroup G] [BorelSpace G]
  [CompactSpace G] [SecondCountableTopology G]

/-- Sweep a fine-strip inequality across a residual tranche. -/
theorem sweep {L X : Profile G} (lx : L ≤ X) (z : TimeGroup G)
    {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) :
    ∃ δ > 0, ∃ V ∈ 𝓝 z, ∀ T : Profile G, support T ⊆ V → (∀ u, T u ≤ δ) →
    ∀ q : Profile G → ℝ,
      (∀ u, ∃ S : Profile G, (∃ d > 0, ∀ᶠ v in 𝓝 u, d ≤ S v) ∧
        ∀ {A B}, B ≤ S → L ≤ A → A+B ≤ X → ∀ v ∈ support S,
          α * (T.right v ⊓ (X-L).zoom z).mass * B.mass ≤ q (A+B) - q A) →
      α * ((X-L).mass-ε) * T.mass ≤ q X - q L := by
  obtain ⟨δ,d,V,v,J,h⟩ := exists_bonus (X-L) z he
  refine ⟨δ,d,V,v,fun T ht hw q hq => ?_⟩
  obtain ⟨hb,hr⟩ := h T ht hw
  suffices qm : q L - α * bonus T J L ≤ q X - α * bonus T J X by
    have b := bonus_add T J L (X-L)
    rw [add_tsub_cancel_of_le lx] at b
    rw [b] at qm
    linear_combination qm + α * hb
  apply climb lx (fun A => q A - α * bonus T J A)
  intro u
  obtain ⟨S,⟨d',p,k⟩,e⟩ := hq u
  refine ⟨S,⟨d',p,k⟩,?_⟩
  intro A B hs hl hx
  specialize e hs hl hx
  rw [bonus_add]
  rcases B.mass_nonneg.eq_or_lt with m|m
  · obtain ⟨c,hc⟩ := (rebate T J).bdd
    have b := bonus_le T J B fun x _ => (le_abs_self _).trans (hc x)
    specialize e u ((p.trans_le k.self_of_nhds).ne')
    rw [← m,mul_zero] at b e
    linear_combination e + α * b
  · have b : bonus T J B ≤ (q (A+B) - q A) / (α * B.mass) * B.mass := by
      refine bonus_le _ _ _ fun y hy => (hr y).trans ((le_div_iff₀ (mul_pos ha m)).mpr ?_)
      have p : 0 < S y := ((B.nonneg_apply y).lt_of_ne hy.symm).trans_le (hs y)
      linear_combination e y p.ne'
    rw [← div_div,div_mul_cancel₀ _ m.ne',le_div_iff₀ ha] at b
    linear_combination b

end OAI.NumberTheory.Langlands.Profile
