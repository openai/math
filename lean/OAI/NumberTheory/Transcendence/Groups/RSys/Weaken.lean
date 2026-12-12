module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
public import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict

/-! Subquotients of restrictions. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}

/-- Systems which are subquotients of restrictions of systems of a given class. -/
def Weaken (p : Pred K I) (L : IntermediateField ℚ ℂ) (r : J → I) : Pred L J :=
  fun _ _ _ X => ∃ (m : FI) (Y : RSys K I m), p Y ∧ X.Subquotient (Y.restrict L r)

variable {p : Pred K I} {q : Pred L J} {n : Type} [DecidableEq n] [Fintype n]

lemma weaken_restrict {X : RSys K I n} (hx : p X) (L) (r : J → I) :
    p.Weaken L r (X.restrict L r) :=
  ⟨FI.of n, X, hx, Subquotient.refl _⟩

lemma TensorClosed.weaken (h : p.TensorClosed) (L) (r : J → I) :
    (p.Weaken L r).TensorClosed where
  unit := weaken_restrict h.unit L r
  sum := by
    rintro _ _ _ _ _ _ _ _ ⟨m, X, hx, hi⟩ ⟨k, Y, hy, hj⟩
    exact ⟨FI.of (m ⊕ k), X.sum Y, h.sum hx hy, hi.sum hj⟩
  tens := by
    rintro _ _ _ _ _ _ _ _ ⟨m, X, hx, hi⟩ ⟨k, Y, hy, hj⟩
    exact ⟨FI.of (m × k), X.tens Y, h.tens hx hy, hi.tens hj⟩
  dual := by
    rintro _ _ _ _ ⟨m, X, hx, hi⟩
    exact ⟨m, X.dual, h.dual hx, hi.dual⟩
  subquotient := by
    rintro _ _ _ _ _ _ _ _ ⟨m, X, hx, hi⟩ hj
    exact ⟨m, X, hx, hj.trans hi⟩

lemma weaken_le {r : J → I} (hq : q.TensorClosed)
    (hr : ∀ {m : Type} [DecidableEq m] [Fintype m] {Y : RSys K I m},
      p Y → q (Y.restrict L r)) :
    p.Weaken L r ≤ q := by
  rintro _ _ _ _ ⟨m, Y, hy, hi⟩
  exact hq.subquotient (hr hy) hi

/-- If the generators match via restriction, then so do the generated classes. -/
lemma generate_weaken_eq (hKL : K ≤ L) (r : J → I)
    (hp : ∀ {m : Type} [DecidableEq m] [Fintype m] {Y : RSys K I m},
      p Y → q (Y.restrict L r))
    (hq : ∀ {m : Type} [DecidableEq m] [Fintype m] {Y : RSys L J m},
      q Y → ∃ X, p X ∧ X.restrict L r = Y) :
    p.Generate.Weaken L r = q.Generate := by
  refine le_antisymm (weaken_le (tensorClosed_generate q) ?_) ?_
  · intro m _ _ Y hy
    exact hy.restrict hKL r fun _ _ _ _ hx => .of (hp hx)
  · refine generate_le ?_ ((tensorClosed_generate p).weaken _ _)
    intro m _ _ Y hy
    obtain ⟨X, hx, rfl⟩ := hq hy
    exact weaken_restrict (.of hx) _ _
end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
