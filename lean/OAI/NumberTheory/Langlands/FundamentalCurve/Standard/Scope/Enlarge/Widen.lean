module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Pose

/-!
# Embedding the lens and residue models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow

variable {k W : Type} [Field k] {P : Pool W} {d : Model k P}
  {E : Nat.Primes → Type}

namespace Scope

/-- Loosen the pole predicate, retaining exactly the same q-tests. -/
structure Enlarge (S T : Scope E d) : Prop where
  pole {p} (e : E p) {a x} : (S.window e).pole a x → (T.window e).pole a x
  q {p} (e : E p) : (T.window e).q = (S.window e).q

namespace Enlarge

variable {S T : Scope E d} (h : Enlarge S T) (l : Probe E)

include h

theorem bound {a f} (b : (S.lens l).Bound a f) : (T.lens l).Bound a f :=
  ⟨b.nonneg, b.pole.mono fun _ => h.pole _⟩

theorem null (f : (S.lens l).seq) :
    (T.lens l).Null f.val ↔ (S.lens l).Null f.val := by
  obtain ⟨a, b⟩ := (S.lens l).safe f
  rw [(h.bound l b).null_iff, b.null_iff]
  simp only [lens, h.q]

theorem subsetSeq : (S.lens l).seq ≤ (T.lens l).seq := by
  rintro f ⟨⟨a, b⟩, word⟩
  exact ⟨⟨a, h.bound l b⟩, word⟩

def atLens : (S.lens l).R →ₐ[k] (T.lens l).R :=
  Ideal.Quotient.liftₐ _ ((T.lens l).send.comp (Subalgebra.inclusion (h.subsetSeq l)))
    fun f n => ((T.lens l).send_zero _).mpr ((h.null l f).mpr n)

theorem injLens : Function.Injective (h.atLens l) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨f, rfl⟩ := (S.lens l).send_surj x
  change (T.lens l).send _ = 0 → _
  rw [Lens.send_zero, Lens.send_zero]
  exact (h.null l f).mp

theorem wordLens {s x} (m : x ∈ (S.lens l).model.onWord s) :
    h.atLens l x ∈ (T.lens l).model.onWord s := by
  obtain ⟨f, m, rfl⟩ := m
  exact ⟨⟨_, h.subsetSeq l f.property⟩, m, rfl⟩

theorem moveLens (p) (x) :
    h.atLens l ((S.lens l).model.move p x) = (T.lens l).model.move p (h.atLens l x) := by
  obtain ⟨_, rfl⟩ := (S.lens l).send_surj x
  rfl

theorem readLens {f x} (r : (S.lens l).Reads f x) :
    (T.lens l).Reads f (h.atLens l x) := by
  obtain ⟨m, rfl⟩ := r
  exact ⟨h.subsetSeq l m, rfl⟩

def atAxis : (a : Axis E) → (S.axis a).R →ₐ[k] (T.axis a).R
  | .gen => AlgHom.id ..
  | .low l | .high l => h.atLens l

abbrev map (a : Pose E) : (S.model a).R →ₐ[k] (T.model a).R := h.atAxis a.axis

theorem inj (a) : Function.Injective (h.map a) := by
  obtain ⟨(_|l|l), _⟩ := a
  · exact fun _ _ e => e
  all_goals exact h.injLens l

theorem reflect (a) {x y} (c : Commute (h.map a x) (h.map a y)) :
    Commute x y :=
  h.inj a (by rw [map_mul, map_mul]; exact c)

/-- Embedding respects the named word; no claim that words reflect. -/
theorem word (a) {s x} (m : x ∈ (S.model a).onWord s) :
    h.map a x ∈ (T.model a).onWord s := by
  obtain ⟨(_|l|l), _⟩ := a
  · exact m
  all_goals exact h.wordLens l m

theorem move (a p x) :
    h.map a ((S.model a).move p x) = (T.model a).move p (h.map a x) := by
  obtain ⟨(_|l|l), _⟩ := a
  · rfl
  all_goals exact h.moveLens l ..

theorem read {a i f x} (r : S.Reads f a i x) : T.Reads f a i (h.map a x) := by
  obtain ⟨(_|l|l), _⟩ := a
  · exact r
  all_goals exact h.readLens l r

end Enlarge
end Scope
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
