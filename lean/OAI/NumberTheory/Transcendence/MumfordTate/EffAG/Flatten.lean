module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RingView

/-! # Existential projection over a finitely presented ring

If S is a finitely presented R-algebra and p a coherent predicate over S,
we can consider p as a coherent predicate over R, with extra variables for
the point of S.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.PP

open MvPolynomial
variable {R S A ι κ : Type} [CommRing R] [CommRing S] [CommRing A]
variable {φ : R →+* S} (v : RingView φ)

/-- Push along a presentation. -/
def push (p : Pred S ι) : Pred R (Fin v.n ⊕ ι) :=
  fun A _ _ ρ x => ∃ σ : S →+* A, σ.comp φ = ρ ∧
    σ ∘ v.gen = x ∘ Sum.inl ∧ p σ (x ∘ Sum.inr)

lemma push_at (p : Pred S ι) [IsLocalRing A] (σ : S →+* A) (x) :
    push v p (σ.comp φ) (Sum.elim (σ ∘ v.gen) x) ↔ p σ x := by
  simp only [push, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨fun ⟨τ, h, g, hτ⟩ => v.ext h g ▸ hτ, fun h => ⟨σ, rfl, rfl, h⟩⟩

lemma push_eq_iff (p : Pred S ι) (q : Pred R (Fin v.n ⊕ ι)) :
    q = push v p ↔
      IsSub q (fun _ _ _ ρ x => v.eqns.Solves ρ (x ∘ Sum.inl)) ∧
      ((fun _ _ _ σ x => q (σ.comp φ) (Sum.elim (σ ∘ v.gen) x)) : Pred S ι) = p := by
  constructor
  · rintro rfl
    refine ⟨?_, pred_ext (fun _ _ _ => push_at v p)⟩
    rintro _ _ _ _ x ⟨σ, rfl, e, _⟩
    rw [← e]
    exact v.solves.map σ
  · rintro ⟨h, rfl⟩
    refine pred_ext ?_
    intro _ _ _ ρ x
    have eta : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by ext (_ | _) <;> rfl
    constructor
    · intro hq
      obtain ⟨σ, rfl, e⟩ := v.lift_exists _ _ (h _ _ hq)
      exact ⟨σ, rfl, e, by dsimp only; rw [e, eta]; exact hq⟩
    · rintro ⟨σ, rfl, e, hq⟩
      rw [e, eta] at hq
      exact hq

lemma desc_polynomial (p : MvPolynomial ι S)
    (g : Fin v.n → κ) (f : ι → κ) :
    ∃ q : MvPolynomial κ R, ∀ ⦃A : Type⦄ [CommRing A] (σ : S →+* A) (a : κ → A),
      σ ∘ v.gen = a ∘ g → eval₂ (σ.comp φ) a q = eval₂ σ (a ∘ f) p := by
  induction p using MvPolynomial.induction_on with
  | C s =>
    obtain ⟨r, rfl⟩ := v.exists_poly s
    exact ⟨rename g r, fun _ _ σ a h => by rw [eval₂_rename, ← h, eval₂_C, eval₂_comp_left]⟩
  | add p p' h h' =>
    obtain ⟨q, h⟩ := h
    obtain ⟨q', h'⟩ := h'
    exact ⟨q + q', fun _ _ σ a e => by rw [eval₂_add, eval₂_add, h σ a e, h' σ a e]⟩
  | mul_X p i h =>
    obtain ⟨q, h⟩ := h
    exact ⟨q * X (f i), fun _ _ σ a e => by
      rw [eval₂_mul, eval₂_mul, h σ a e, eval₂_X, eval₂_X]; rfl⟩

lemma desc_clause (c : Clause S ι) :
    ∃ d : Clause R (Fin v.n ⊕ ι), ∀ ⦃A : Type⦄ [CommRing A] (σ : S →+* A) x,
      clauseHolds d (σ.comp φ) (Sum.elim (σ ∘ v.gen) x) ↔ clauseHolds c σ x := by
  choose q h using fun p : MvPolynomial (ι ⊕ Fin c.1) S =>
    desc_polynomial v p (Sum.inl ∘ Sum.inl) (Sum.map Sum.inr id)
  refine ⟨⟨c.1, c.2.map q⟩, ?_⟩
  intro _ _ σ x
  refine exists_congr fun w => ?_
  rw [List.forall_mem_map]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [h p σ _ (by rfl), Sum.elim_comp_map, Sum.elim_comp_inr, Function.comp_id]

lemma desc_expr (e : Expr S ι) :
    ∃ d : Expr R (Fin v.n ⊕ ι), ∀ ⦃A : Type⦄ [CommRing A] (σ : S →+* A) x,
      holds d (σ.comp φ) (Sum.elim (σ ∘ v.gen) x) ↔ holds e σ x := by
  choose d h using desc_clause (ι := ι) v
  exact ⟨e.map d, fun _ _ σ x => by rw [holds_on_map]; simp [h, holds]⟩

namespace Definable

lemma expr (e : Expr R ι) : Definable (fun _ _ _ ρ x => holds e ρ x) :=
  ⟨e, fun _ _ _ _ _ => Iff.rfl⟩

lemma solves (E : Eqns R ι) : Definable (fun _ _ _ ρ x => E.Solves ρ x) :=
  eqns E.rels

lemma push {p : Pred S ι} (hp : Definable p) : Definable (PP.push v p) := by
  obtain ⟨e, he⟩ := hp
  obtain ⟨d, hd⟩ := desc_expr v e
  have h := ((solves v.eqns).reindex Sum.inl).and (expr d)
  refine (push_eq_iff v p _).mpr ?_ ▸ h
  refine ⟨fun _ _ _ _ _ => And.left, pred_ext fun _ _ _ σ x => ?_⟩
  rw [hd, he σ x, Sum.elim_comp_inl, and_iff_right (v.solves.map σ)]

lemma push_exists {φ : R →+* S} {p : Pred S ι} (hp : Definable p)
    (w : RingView φ) :
    Definable (fun A _ _ ρ x => ∃ σ : S →+* A, σ.comp φ = ρ ∧ p σ x) :=
  (((hp.push w).reindex Sum.swap).proj).congr fun _ _ _ _ _ =>
    ⟨fun ⟨_, _, h, _, g⟩ => ⟨_, h, g⟩, fun ⟨_, h, g⟩ => ⟨_, _, h, rfl, g⟩⟩

end Definable

end OAI.NumberTheory.Transcendence.Effective.PP
