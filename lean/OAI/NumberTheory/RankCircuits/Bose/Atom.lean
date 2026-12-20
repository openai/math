module

public import OAI.NumberTheory.RankCircuits.Bose.Stock

/-! # One-site devices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

/-- A one-site device. -/
structure Here (s : S) (D : Device S A) : Prop where
  rel : ∀ i x y, D.loc.rel i x y ↔ (i = s → x = y)

lemma here_pure (s : S) (a : A) : Here s (pure a) :=
  ⟨fun _ _ _ => iff_of_true trivial (fun _ => rfl)⟩
lemma here_atom {X : Type} (s : S) (w : X → ℝ) (f : X → A) : Here s (atom s w f) :=
  ⟨fun _ _ _ => .rfl⟩

variable {P} {s : S} {D E : Device S A}

lemma Here.prod [Mul A] (h : Here s D) (k : Here s E) : Here s (D.prod E) := by
  refine ⟨fun i x y => ?_⟩
  change (_ ∧ _) ↔ _
  rw [h.rel,k.rel]
  exact ⟨fun ⟨h,k⟩ e => Prod.ext (h e) (k e),
    fun h => ⟨fun e => congrArg Prod.fst (h e),fun e => congrArg Prod.snd (h e)⟩⟩

lemma Here.bonus (h : Here s D) (c) : Here s (D.bonus c) := ⟨h.rel⟩
lemma Here.map (h : Here s D) (f : A → B) : Here s (D.map f) := ⟨h.rel⟩

lemma here_pi [CommMonoid A] {I : Type} [Fintype I] {D : I → Device S A}
    (h : ∀ i, Here s (D i)) : Here s (pi D) := by
  refine ⟨fun u x y => ⟨fun h' e => funext fun i => ((h i).rel ..).1 (h' i) e, ?_⟩⟩
  intro h' i
  exact ((h i).rel ..).2 (fun e => congrFun (h' e) i)

lemma Here.loc (hD : Here s D) (hE : Here s E) (f : D.X → E.X) :
    D.loc.Local E.loc f :=
  fun _ _ _ h => (hE.rel ..).2 (fun e => congrArg f ((hD.rel ..).1 h e))

variable [AddCommMonoid A] [Module K A]

lemma here_le (hD : Here s D) (hE : Here s E) (f : D.X → E.X)
    (he : ∀ x, D.val x = E.val (f x)) (hw : ∀ x, D.w x ≤ E.w (f x)) :
    Le P D E :=
  le_of f (hD.loc hE _) he hw

lemma here_le_mul (hD : Here s D) (hE : Here s E)
    (f : D.X → E.X) (g : D.X → K)
    (he : ∀ x, D.val x = g x • E.val (f x))
    (hw : ∀ x, g x ≠ 0 → D.w x + Real.log (v (g x)) ≤ E.w (f x)) :
    Le P D E :=
  le_mul f g (hD.loc hE _)
    (Layout.At.pure (s:=s) (fun _ _ h => congrArg g ((hD.rel ..).1 h rfl))) he hw

lemma here_le_sum (hD : Here s D) (hE : Here s E) {Y : Type}
    (f : D.X → Y → E.X) (g : D.X → Y → K) (F : D.X → Finset Y)
    (he : ∀ x, D.val x = ∑ y ∈ F x, g x y • E.val (f x y))
    (hw : ∀ x y, y ∈ F x → g x y ≠ 0 → D.w x + Real.log (v (g x y)) ≤ E.w (f x y)) :
    Le P D E := by
  refine le_sum ((Set.finite_singleton s).subset (Layout.supp_atom s Y))
    (fun p => f p.1 p.2) (fun p => if p.2 ∈ F p.1 then g p.1 p.2 else 0)
    ?_ (Layout.At.pure (s:=s) ?_) F (fun _ _ h => Or.inl (ite_eq_right h)) ?_ ?_
  · intro i p q h
    apply (hE.rel ..).2
    intro e
    rw [Prod.ext ((hD.rel ..).1 h.1 e) (h.2 e)]
  · intro p q h
    rw [Prod.ext ((hD.rel ..).1 h.1 rfl) (h.2 rfl)]
  · intro x
    exact (he x).trans (Finset.sum_congr rfl (fun y hy => by simp [hy]))
  · rintro ⟨x,y⟩
    intro hy _
    by_cases h : y ∈ F x
    · simpa only [ite_eq_left h] using hw x y h (by simpa [h] using hy)
    · simp [h] at hy

end Device
