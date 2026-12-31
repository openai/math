module

public import OAI.NumberTheory.Langlands.Probe.CurryAPI
public import OAI.NumberTheory.Langlands.Probe.Stack
public import OAI.NumberTheory.Langlands.Probe.Travel
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Assembling rational price models
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

variable {ι κ G : Type}
  {d : ι → ℕ} {e : κ → ℕ} {A : DGCat.{0}} [Stable A]

lemma AxisCurry.stacked [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (c : AxisCurry G d e A) (x) :
    Nonempty (c.cur.h ⋙ stack (tests G d (cat G e A)) (tests G e A) x ≅
      tests G (Sum.elim d e) A x) := by
  unfold stack
  rw [← CategoryTheory.Functor.assoc]
  have := c.corner (x ∘ Sum.inl) (x ∘ Sum.inr)
  rwa [show Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x from
    funext (by rintro (_|_) <;> rfl)] at this

variable [Fintype ι] [Fintype κ]

lemma empty_priced_id [IsEmpty ι] (d : ι → ℕ) (C : TriCat.{0}) :
    Priced d (fun _ => 𝟭 C) := by
  intro P
  refine ⟨fun _ => P.val, ?_⟩
  exact {
    exact _ := C.exact_id
    complete _ := P.property
    continuousOn := continuousOn_const
    charge X := ⟨MvPolynomial.C (P.val.Z X), isEmptyElim, by simp, by simp⟩
    eval_ge _ _ h := by simpa [right]
    eval_low _ _ h := by simpa [left]
    eval_mass _ _ := ⟨1, one_pos, by simp⟩
    recover_ge _ _ h := by simpa [left] using h.self_of_nhds
    recover_low _ _ h := by simpa [right] using h.self_of_nhds

    recover_mass _ :=
      ⟨{0}, 1, one_pos, fun _ _ _ h => by simpa using h 0 (Finset.mem_singleton_self _)⟩
  }

lemma empty_priced [IsEmpty ι] (h : (tests ℚ d A 0).IsEquivalence) :
    Priced d (tests ℚ d A) := by
  refine (empty_priced_id d A.triCat).of_equivalence (tests ℚ d A 0)
    (eval_exact ..) (eval_exact _ _ _) (fun x X => ?_)
  rw [show x = 0 from Subsingleton.elim ..]
  exact ⟨Iso.refl _⟩

lemma Relabel.priced (r : Relabel d e) (h : Priced e (tests ℚ e A)) :
    Priced d (tests ℚ d A) := by
  have := r.symm.equivalence (G := ℚ) A
  refine (h.reframe r.reframe).of_equivalence (r.symm.res A).h
    (r.symm.res A).exact (eval_exact _ _ _) (fun x X => ?_)
  change Nonempty (_ ≅ ((r.symm.res A).h ⋙ eval ℚ e A (r.level x)).obj X)
  rw [eval_res, show r.symm.level (r.level x) = x by ext; simp [Relabel.symm]]
  exact ⟨Iso.refl _⟩

variable [ComparisonAPI]

lemma AxisCurry.priced (c : AxisCurry ℚ d e A)
    (outer : Priced d (tests ℚ d (cat ℚ e A)))
    (inner : Priced e (tests ℚ e A)) :
    Priced (Sum.elim d e) (tests ℚ (Sum.elim d e) A) := by
  have := c.equiv
  exact (inner.stack outer).of_equivalence c.cur.h c.cur.exact (eval_exact _ _ _)
    (fun x X => ⟨(c.stacked x).some.symm.app X⟩)


/-- Reduction of the pricing theorem to the case of one axis. -/
lemma pricing_of_unit [CurryAPI.{0}]
    (empty : ∀ (A : DGCat.{0}) [Stable A],
      (tests ℚ (0 : Fin 0 → ℕ) A 0).IsEquivalence)
    (unary : ∀ (d : Unit → ℕ) (A : DGCat.{0}) [Stable A], Priced d (tests ℚ d A)) :
    PricingAPI where
  priced {ι} _ d :=
    axes_induction (fun _ _ d => ∀ A : DGCat.{0}, ∀ [Stable A], Priced d (tests ℚ d A))
      (fun A _ => empty_priced (empty A))
      (fun h _ A _ => (axisCurry ℚ _ _ A).priced (unary _ _) (h A))
      (fun r h A _ => r.priced (h A)) ι d

section

variable [PricingAPI]

/-- Price packaged with completeness. -/
abbrev run (d : ι → ℕ) := (priced d A).run

lemma AxisCurry.display (c : AxisCurry ℚ d e A)
    (P : {p : Price A.triCat // p.Complete}) {z} (hz : z ∈ upper) :
    (price (Sum.elim d e) P z).Display
      (price d (run e P (z ∘ Sum.inr)) (z ∘ Sum.inl)) c.cur.h :=
  (model (Sum.elim d e) P).toView.display ((Probe.priced e A).stack_model (Probe.priced d _) P)
    c.cur.h ⟨c.cur.enh,⟨eqToIso c.cur.enh_h⟩⟩
    (fun x X => .of_iso ⟨(c.stacked x).some.symm.app X⟩) hz

end
end OAI.NumberTheory.Langlands.Probe
