module

public import OAI.NumberTheory.Transcendence.Eff.Galois
public import OAI.NumberTheory.Transcendence.Eff.Determinism

/-!
# Lifting a Galois orbit tuple to a computable automorphism
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

lemma can_surj_nat :
    Can (ALL (α : Type*) [ERep α] [Nonempty α],
      enumerate α ⟶ₑ semiEqE α ⟶ₑ FIND f : ℕ → α, Function.Surjective f) := by
  classical
  eff_intro α _ _ hen heq
  eff_obtain x := can_element α inferInstance
  · eff
  eff_obtain r cov (alg) := hen
  let f (i : ℕ) := if h : ∃ y, r i y then h.choose else x
  eff_use f
  · eff_intro i
    eff_cases h : ∃ y, r i y
    · eff
    · eff_apply alg eff_snd i (f i) (by simp only [f, dite_eq_left h]; exact h.choose_spec)
      eff
    · simp only [f, dite_eq_right h]; eff
  · intro y
    obtain ⟨i,hy⟩ := cov y
    use i
    have h : ∃ y, r i y := ⟨y,hy⟩
    have det := alg.unwrap.2 i (natArg i) (natArg_out i)
    simp only [f, dite_eq_left h]
    exact deterministic heq.can (det _ h.choose_spec) (det _ hy)

variable (K : IntermediateField ℚ ℂ)

def cylinderSet (p : List qbar × List qbar) : Set (GK K) :=
  {σ | p.1.map σ.val = p.2}

open Filter Topology in
lemma isClosed_cylinderSet (p : List qbar × List qbar) :
    IsClosed (cylinderSet K p) := by
  rw [isClosed_iff_frequently]
  intro σ h
  have he (l : List qbar) :
      ∀ᶠ τ : GK K in 𝓝 σ, l.map τ.val = l.map σ.val := by
    induction l with
    | nil => exact Eventually.of_forall fun _ => rfl
    | cons x l ih =>
      have hx := (continuous_krull_iff.mp continuous_subtype_val x
        (Algebra.IsAlgebraic.isAlgebraic _)) σ
      filter_upwards [ih, hx] with τ hl hx
      simp [hl,hx]
  obtain ⟨τ,hτ,he⟩ := (h.and_eventually (he p.1)).exists
  exact he.symm.trans hτ

@[effect] lemma can_nonempty_cylinderSet [GQOrbit] :
    Can (ALL K, nfData K ⟶ₑ INPUT p, getE (cylinderSet K p).Nonempty) := by
  eff_intro K _ p
  eff_obtain s hs := can_GK_orbit K p.1
  · eff
  · eff
  eff_via p.2 ∈ s
  · eff
  · exact propext (hs p.2)

/-- Given a tuple and a conjugate (over the number field K),
find a Galois element giving this, with action computable on qbar. -/
lemma can_lift_GK [GQOrbit] :
    Can (ALL K, nfData K ⟶ₑ INPUT l m : List qbar,
      ALL _ : ∃ σ : GK K, l.map σ.val = m,
      SOME σ : GK K, ensureE (l.map σ.val = m) (getE (σ.val : qbar → qbar))) := by
  eff_intro K _ l m horb
  eff_obtain e surj := can_surj_nat qbar
  · eff
  · eff
  eff_obtain y hy := can_choose_find (ℕ × List qbar × List qbar) (fun _ => qbar)
    (fun p y => (cylinderSet K p.2).Nonempty →
      (cylinderSet K (e p.1 :: p.2.1, y :: p.2.2)).Nonempty)
  · eff
  · eff_intro p
    eff_search
    · by_cases h : (cylinderSet K p.2).Nonempty
      · obtain ⟨σ,hσ⟩ := h
        use σ.val (e p.1)
        exact fun _ => ⟨σ, congrArg (_ :: ·) hσ⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    · eff
    · eff
  let u : ℕ → List qbar × List qbar :=
    Nat.rec (l,m) fun n p => (e n :: p.1, y (n,p) :: p.2)
  have step (n : ℕ) (σ : GK K) (h : σ ∈ cylinderSet K (u (n+1))) :
      σ.val (e n) = y (n,u n) ∧ σ ∈ cylinderSet K (u n) :=
    List.cons.inj h
  have non (n : ℕ) : (cylinderSet K (u n)).Nonempty := by
    induction n with
    | zero => exact horb
    | succ n ih => exact hy (n,u n) ih
  obtain ⟨σ,hσ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => cylinderSet K (u n))
    (fun n τ h => (step n τ h).2)
    non
    (isClosed_cylinderSet K _).isCompact
    (fun _ => isClosed_cylinderSet K _)
  rw [Set.mem_iInter] at hσ
  eff_use σ
  eff_split
  · eff_have : getE u
    · unfold u
      eff
    eff_intro x
    eff_obtain n hn : FIND n, e n = x
    · eff_search
      · exact surj x
      · eff
      · eff
    rw [← hn, (step n σ (hσ (n+1))).1]
    eff
  · exact hσ 0

end OAI.NumberTheory.Transcendence.Effective
