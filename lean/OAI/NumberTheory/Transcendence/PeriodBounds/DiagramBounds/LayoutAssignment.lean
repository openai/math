module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.DiagramProducts

/-!
# Filling a fixed layout

A roster of seeds and anchors can be padded to fill a fixed set of
Seats in a color-preserving way; moreover the total label group is
unchanged up to additive bijection. Empty bands take care of filling
unused seed positions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit BundleLabels
open scoped Alphabet

variable [Digit] {B : Type}

abbrev Seats (B : Type) (N : ℕ) := (B × Fin N) ⊕ (Bool × Fin N)

def place {N : ℕ} (c : B ⊕ Bool) (i : Fin N) : Seats B N :=
  Sum.map (·, i) (·, i) c

namespace Seating

/-- Label package. -/
structure Row where
  X : Type
  [grp : AddCommGroup X]
  [alpha : Alphabet X]

attribute [instance] Row.grp Row.alpha

def trivialRow : Row where X := Unit

variable (I : B → Type) (R : B → ℕ → Type)

structure Bin (b : B) where
  r : Region
  g : R b r.len

variable {N : ℕ}

def Entry : Seats B N → Type 1
  | .inl z => ULift.{1} (Bin R z.1)
  | .inr _ => Row

variable {R} [∀ b, Finite (I b)]

def wire : {z : Seats B N} → Entry R z → Row
  | .inl z, e => { X := I z.1 × Bool → Word (ULift.down e).r }
  | .inr _, e => e

def feed : {z : Seats B N} → (e : Entry R z) → Feed I R (wire I e).X
  | .inl z, e => .seed z.1 (ULift.down e).r (ULift.down e).g (.refl _)
  | .inr z, _ => .anchor z.1

variable (R) in
/-- A seated roster. -/
structure Plan (N : ℕ) where
  entry (z : Seats B N) : Entry R z

def Plan.src [Finite B] (p : Plan R N) : Sources I R where
  J := Seats B N
  X z := (wire I (p.entry z)).X
  feed z := feed I (p.entry z)

def Plan.bin (p : Plan R N) (z : B × Fin N) : Bin R z.1 :=
  ULift.down (p.entry (.inl z))

def Plan.Fits (k : ℝ) (p : Plan R N) : Prop :=
  ∀ z, (p.bin z).r.len ≤ N * Real.log k

end Seating

section Helper

variable {J K : Type} {a : J → K}

omit [Digit] in
private lemma addr (ha : Function.Injective a)
    {S : K → Type*} (A : ∀ j, S (a j) → Prop) (B : ∀ k, S k → Prop)
    (h : ∀ j, ∃ s, A j s) (g : ∀ k, ∃ s, B k s) :
    ∃ f : ∀ k, S k, (∀ j, A j (f (a j))) ∧ ∀ k ∉ Set.range a, B k (f k) := by
  have h0 (k : K) : ∃ s, (∀ j (e : k = a j), A j (e ▸ s)) ∧
      (k ∉ Set.range a → B k s) := by
    by_cases e : k ∈ Set.range a
    · obtain ⟨j, rfl⟩ := e
      obtain ⟨s, hs⟩ := h j
      exact ⟨s, fun i e => by cases ha e; exact hs, fun n => (n ⟨j, rfl⟩).elim⟩
    · obtain ⟨s, hs⟩ := g k
      exact ⟨s, fun j t => (e ⟨j, t.symm⟩).elim, fun _ => hs⟩
  choose f hf gf using h0
  exact ⟨f, fun j => hf _ j rfl, gf⟩

variable {X : J → Type} {Y : K → Type}
  [∀ j, AddCommGroup (X j)] [∀ k, AddCommGroup (Y k)]

omit [Digit] in
private lemma project_addr (ha : Function.Injective a)
    (e : ∀ j, Y (a j) ≃+ X j) (he : ∀ k ∉ Set.range a, Subsingleton (Y k)) :
    ∃ f : (∀ k, Y k) ≃+ (∀ j, X j), ∀ x j, f x j = e j (x (a j)) := by
  let f : (∀ k, Y k) →+ (∀ j, X j) :=
    { toFun := fun y j => e j (y (a j))
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add .. }
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro y w h
    funext k
    by_cases hk : k ∈ Set.range a
    · obtain ⟨j, rfl⟩ := hk
      exact (e j).injective (congrFun h j)
    · exact (he k hk).elim ..
  · intro x
    obtain ⟨y, h, _⟩ := addr ha (fun j y => e j y = x j) (fun _ _ => True)
      (fun j => (e j).surjective _) (fun _ => ⟨0, trivial⟩)
    exact ⟨y, funext h⟩

private lemma project_states (ha : Function.Injective a)
    (e : ∀ j, Y (a j) ≃+ X j) (he : ∀ k ∉ Set.range a, Subsingleton (Y k))
    [Finite K] [Finite J] :
    ∃ f : (∀ k, Y k) ≃+ (∀ j, X j),
    ∀ {A : Arena} (x : ∀ j, A (X j)) (y : ∀ k, A (Y k)),
      (∀ j, run (e j).toEquiv (y (a j)) = x j) →
      packPi x = run f.toEquiv (packPi y) := by
  obtain ⟨f, hf⟩ := project_addr ha e he
  refine ⟨f, ?_⟩
  let := Fintype.ofFinite J
  let := Fintype.ofFinite K
  intro A x y h
  apply label_injective
  rw [label_packPi, label_run, label_packPi]
  apply Fintype.prod_of_injective a ha
  · intro k hk
    have := he k hk
    let : Unique (Y k) := ⟨⟨0⟩, fun _ => Subsingleton.elim ..⟩
    rw [show y k = run (Equiv.ofUnique Unit (Y k)) (vac (X := A.S)) from Subsingleton.elim ..]
    rw [label_run, label_vac]
  · intro j
    rw [← h, label_run]
    congr 1
    funext w
    apply (e j).injective
    change e j ((e j).symm _) = e j _
    rw [AddEquiv.apply_symm_apply, ← hf]
    exact (congrFun (f.apply_symm_apply _) j).symm

end Helper

namespace Seating

variable {I : B → Type} [∀ b, Finite (I b)] {R : B → ℕ → Type}
  {N : ℕ} {k : ℝ}

private def Prepared (k : ℝ) {z : Seats B N} (e : Entry R z) : Prop :=
  (feed I e).Fits N k

private def Match {X : Type} [AddCommGroup X] [Alphabet X]
    (x : Feed I R X) {z : Seats B N} (e : Entry R z) : Prop :=
  ∃ g : (wire I e).X ≃+ X, ∀ {A : Arena} T (song : BlockStates I R A),
    run g.toEquiv ((feed I e).emit T song) = x.emit T song

private lemma copy {X : Type} [AddCommGroup X] [Alphabet X]
    (x : Feed I R X) (hx : x.Fits N k) (i : Fin N) :
    ∃ e : Entry R (place x.color i), Prepared (I := I) k e ∧ Match x e := by
  cases x with
  | anchor _ =>
    exact ⟨show Row from { X := X }, hx, .refl _, fun _ _ => run_id _⟩
  | seed b r g e =>
    exact ⟨ULift.up (⟨r, g⟩ : Bin R b), hx, e, fun _ s =>
      congrArg (run e.toEquiv) (run_id (s b r g))⟩

private lemma empty (hR : ∀ b, Nonempty (R b 0)) (hk : 1 ≤ k)
    (z : Seats B N) :
    ∃ e : Entry R z, Prepared (I := I) k e ∧ Subsingleton ((wire I e).X) := by
  cases z with
  | inr _ => exact ⟨trivialRow, trivial, inferInstanceAs (Subsingleton Unit)⟩
  | inl z =>
    obtain ⟨g⟩ := hR z.1
    refine ⟨ULift.up (⟨.point 0, g⟩ : Bin R z.1), ?_, ?_⟩
    · change ((Region.point 0).len : ℝ) ≤ _
      simp only [Region.len_point, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hk)
    · change Subsingleton (I z.1 × Bool → ZMod (Digit.val ^ 0))
      rw [pow_zero]
      infer_instance

def Plan.Reset [Finite B] (p : Plan R N) (s : Sources I R) : Prop :=
  ∃ e : (p.src I).Z ≃+ s.Z, ∀ {A : Arena} T (song : BlockStates I R A),
    s.emit T song = run e.toEquiv ((p.src I).emit T song)

theorem seat [Finite B] (hR : ∀ b, Nonempty (R b 0)) (hk : 1 ≤ k)
    (s : Sources I R) (hs : s.Small N k) :
    ∃ (p : Plan R N) (e : (p.src I).Z ≃+ s.Z), p.Fits k ∧
      ∀ {A : Arena} T (song : BlockStates I R A),
        s.emit T song = run e.toEquiv ((p.src I).emit T song) := by
  let num := (Finite.equivFin s.J).toEmbedding.trans (Fin.castLEEmb hs.card)
  let a (j : s.J) := place (s.feed j).color (num j)
  have wn (c : B ⊕ Bool) (i : Fin N) : Sum.elim Prod.snd Prod.snd (place c i) = i := by
    cases c <;> rfl
  have ha : Function.Injective a := fun _ _ h =>
    num.injective ((wn _ _).symm.trans ((congrArg _ h).trans (wn _ _)))
  obtain ⟨e, w, u⟩ := addr ha
    (fun j e => Prepared (I := I) k e ∧ Match (s.feed j) e)
    (fun _ e => Prepared (I := I) k e ∧ Subsingleton ((wire I e).X))
    (fun j => copy (s.feed j) (hs.fits j) (num j)) (empty hR hk)
  have t (z : Seats B N) : Prepared (I := I) k (e z) := by
    by_cases h : z ∈ Set.range a
    · obtain ⟨j, rfl⟩ := h
      exact (w j).1
    · exact (u z h).1
  choose g wg using fun j => (w j).2
  obtain ⟨f, wf⟩ := project_states ha g (fun z h => (u z h).2)
  exact ⟨⟨e⟩, f, fun z => t (.inl z), fun T song => wf _ _ fun j => wg j T song⟩

end Seating
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
