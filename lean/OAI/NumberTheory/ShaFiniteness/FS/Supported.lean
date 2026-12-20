module

public import OAI.NumberTheory.ShaFiniteness.FS.Spec

/-!
# Stability for operators with controlled support
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Stage Obj

variable {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
  {n : ℕˢ} {f : Op S K G} {H H' : Set G}

namespace Op

omit [HIdx S] [Group G] in
lemma Supported.inter (h : f.Supported H) (h' : f.Supported H') : f.Supported (H ∩ H') := by
  standardize with h h'
  exact fun _ _ _ hz => ⟨h _ _ _ hz, h' _ _ _ hz⟩

omit [HIdx S] [Group G] in
lemma Supported.finset (h : f.Supported H) (hf : f.FiniteSupport) :
    ∃ s : Finset G, ↑s ⊆ H ∧ f.Supported s := by
  obtain ⟨s,hs,h'⟩ := hf
  exact ⟨(hs.inter_of_right H).toFinset, by simp, by simpa using h.inter h'⟩

lemma Supported.commute_gate (h : f.Supported H) (hf : f.FiniteSupport)
    {g : G} (hg : ∀ g' ∈ H, Commute g' g) :
    Commute f (gate g) := by
  obtain ⟨s, hs, he⟩ := h.finset hf
  rw [he.expand]
  apply Commute.sum_left
  intro g' hg'
  apply ((pure_piece f g').commute g).mul_left
  rw [Commute, SemiconjBy, ← gate_mul, ← gate_mul, (hg g' (hs hg')).eq]

end Op

open Op
variable [NumberField K] [Fits S n] {C : Stage} {V : C.Obj}
  {act : Op S K G → (V ⟶ₒ V)}

lemma SpecAction.Stable.supported {U : V.Cut} (h : Stable n act U) (ha : SpecAction n act)
    (hf : f.Rat n) (hs : f.Supported H)
    (hg : ∀ g ∈ H, (act (gate g)).Stable U) :
    (act f).Stable U := by
  obtain ⟨s, hsub, he⟩ := hs.finset hf.supp
  rw [he.expand, ha.sum (fun _ _ => (hf.piece _).mul (rat_gate _))]
  apply Hom.Stable.sum
  intro g hgs
  rw [ha.mul (hf.piece g) (rat_gate _)]
  exact Hom.Stable.mul (h (hf.piece _) (pure_piece ..)) (hg g (hsub hgs))

end OAI.NumberTheory.ShaFiniteness
