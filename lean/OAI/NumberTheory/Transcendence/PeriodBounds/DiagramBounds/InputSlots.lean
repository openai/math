module

import all OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.LayoutAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.LayoutAssignment

/-!
# The original slots in the recipe

Factors out (and strengthens) Positioned of Cameo/Proof/Palace,
which adapts Seats. As there: private imports for substantial
reuse (project_states etc.); changing Seats itself could be expensive
to build downstream. Credits also Tail, OpenAI MSS incl. *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Seating

open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

namespace Positioned

variable [Digit] {B : Type} {I : B → Type} {R : B → ℕ → Type}
  {N : ℕ} {k : ℝ}

def like {X : Type} [AddCommGroup X] [Alphabet X]
    (i : Fin N) (x : Feed I R X) :
    Entry R (place x.color i) :=
  match x with
  | .anchor _ => show Row from { X := X }
  | .seed b r g _ => ULift.up (⟨r, g⟩ : Bin R b)

def pad (g : ∀ b, R b 0) : (z : Seats B N) → Entry R z
  | .inl z => ULift.up (⟨.point 0, g z.1⟩ : Bin R z.1)
  | .inr _ => trivialRow

variable [∀ b, Finite (I b)]

private lemma like_spec {X : Type} [AddCommGroup X] [Alphabet X]
    (x : Feed I R X) (hx : x.Fits N k) (i : Fin N) :
    Prepared (I := I) k (like i x) ∧ Match x (like i x) := by
  cases x with
  | anchor _ =>
    exact ⟨hx, .refl _, fun _ _ => run_id _⟩
  | seed b r g e =>
    exact ⟨hx, e, fun _ s =>
      congrArg (run e.toEquiv) (run_id (s b r g))⟩

private lemma pad_spec (g : ∀ b, R b 0) (hk : 1 ≤ k) (z : Seats B N) :
    Prepared (I := I) k (pad g z) ∧ Subsingleton ((wire I (pad g z)).X) := by
  cases z with
  | inr _ => exact ⟨trivial, inferInstanceAs (Subsingleton Unit)⟩
  | inl z =>
    refine ⟨?_, ?_⟩
    · change ((Region.point 0).len : ℝ) ≤ _
      simp only [Region.len_point, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hk)
    · change Subsingleton (I z.1 × Bool → ZMod (Digit.val ^ 0))
      rw [pow_zero]
      infer_instance

theorem positioned [Finite B]
    (g : ∀ b, R b 0) (hk : 1 ≤ k)
    (s : Sources I R) (hs : s.Small N k) :
    ∃ p : Plan R N, p.Fits k ∧ p.Reset s ∧
    ∃ num : s.J ↪ Fin N,
      Function.Injective (fun j => place (s.feed j).color (num j)) ∧
      (∀ j, p.entry (place (s.feed j).color (num j)) = like (num j) (s.feed j)) ∧
      ∀ z ∉ Set.range (fun j => place (s.feed j).color (num j)), p.entry z = pad g z := by
  let num := (Finite.equivFin s.J).toEmbedding.trans (Fin.castLEEmb hs.card)
  let a (j : s.J) := place (s.feed j).color (num j)
  have wn (c : B ⊕ Bool) (i : Fin N) : Sum.elim Prod.snd Prod.snd (place c i) = i := by
    cases c <;> rfl
  have ha : Function.Injective a := fun _ _ h =>
    num.injective ((wn _ _).symm.trans ((congrArg _ h).trans (wn _ _)))
  obtain ⟨e, w, u⟩ := addr ha
    (S := Entry R)
    (fun j e => e = like (num j) (s.feed j)) (fun z e => e = pad g z)
    (fun _ => ⟨_,rfl⟩) (fun _ => ⟨_,rfl⟩)
  have t (z : Seats B N) : Prepared (I := I) k (e z) := by
    by_cases h : z ∈ Set.range a
    · obtain ⟨j, rfl⟩ := h
      rw [w]
      exact (like_spec _ (hs.fits j) _).1
    · rw [u z h]
      exact (pad_spec g hk z).1
  choose iso hIso using fun j => show Match (s.feed j) (e (a j)) by
    rw [w]
    exact (like_spec _ (hs.fits j) _).2
  obtain ⟨f, wf⟩ := project_states ha (Y := fun z => (wire I (e z)).X) iso (fun z h => by
    rw [u z h]
    exact (pad_spec g hk z).2)
  exact ⟨⟨e⟩, fun z => t (.inl z),
    ⟨f, fun T song => wf _ _ fun j => hIso j T song⟩,
    num, ha, w, u⟩

end Positioned

variable [Digit] {B : Type}
variable {I : B → Type} [∀ b, Finite (I b)] {R : B → ℕ → Type}
  {N : ℕ} {k : ℝ}

/-- For Golf reuse: via the stronger Filed claim. -/
theorem seat_reuse [Finite B] (hR : ∀ b, Nonempty (R b 0)) (hk : 1 ≤ k)
    (s : Sources I R) (hs : s.Small N k) :
    ∃ (p : Plan R N) (e : (p.src I).Z ≃+ s.Z), p.Fits k ∧
      ∀ {A : Arena} T (song : BlockStates I R A),
        s.emit T song = run e.toEquiv ((p.src I).emit T song) := by
  obtain ⟨p,h,⟨e,w⟩,-⟩ := Positioned.positioned (fun b => (hR b).some) hk s hs
  exact ⟨p,e,h,w⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Seating
