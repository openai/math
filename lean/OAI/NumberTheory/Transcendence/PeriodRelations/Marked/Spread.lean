module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Stratification
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Realization
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Format

/-!
# Spreading in marked coordinates

Assembly nodes:

* `Marked.Spread`: over function fields and their affine models.
* `Marked.Stratified`: existence of the required markings in
  geometric formats (paper 3 §3). Also convenience
  `Stratification.format` keeping the original input coordinates.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

variable {A : Type} [CommRing A]

/-- A frame (of some finite rank). -/
def Markable (X : Cell (SchFT A)) (i : ℤ) : Prop :=
  ∃ n, Nonempty (Frame X i (Fin n))

/-- Gauge image as set of matrices. -/
def Template.image {k : Type} [Field k]
    {n : Type} [DecidableEq n] [Fintype n]
    (T : Template A n) (s : k →+* ℂ) (t : A →+* k) :
    Set (Matrix n n ℂ) :=
  Set.range (fun g => ((T.gsys s t).T g).val)

/-- Spreading API. -/
class Spread : Prop where
  /-- A single family of cohomologies can always be marked, upon
  enlarging the affine model of the function field. -/
  frame {k : Type} [Field k] [CharZero k]
    (M : ModelQ k) (X : Cell (SchFT M)) (i : ℤ) :
    ∃ (N : ModelQ k) (e : M ≤ N),
      Markable (Fiber.std X (ModelQ.into e)).cell i
  /-- There is a tame envelope for the gauge group, exact
  on function field points (all embeddings). -/
  envelope {k : Type} [Field k] [CharZero k]
    {n : Type} [DecidableEq n] [Fintype n]
    (M : ModelQ k) (T : Template M n) :
    ∃ (N : ModelQ k) (e : M ≤ N) (G : (Sp N).pt ℂ → Set (Matrix n n ℂ)),
      Tame.Step G ∧
      (∀ s : k →+* ℂ, G (Sp.pt (s.comp N.inc)) = T.image s M.inc) ∧
      (∀ {L : Type} [Field L] (s : L →+* ℂ) (t : N →+* L),
        T.image s (t.comp (ModelQ.into e)) ⊆ G (Sp.pt (s.comp t)))

/-- Availability of frames after finite algebraic stratification,
simultaneously for finitely many inputs to a tensor word.
Strata are locally closed (quotient by an ideal, then localization),
with bijective covering on field-valued points.
-/
def Stratified : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    {ι : Type} [Finite ι] (X : ι → Cell (SchFT A)) (i : ι → ℤ),
    ∃ s : Stratification A,
      ∀ c ∈ s.parts, ∀ j, Markable (Fiber.std (X j) c.incl).cell (i j)

namespace Stratification

variable [Algebra ℚ A] [Algebra.FiniteType ℚ A] (s : Stratification A)
  {r : ℕ} (x : Fin r → A)
  (hx : Function.Injective (fun t : A →+* ℂ => t ∘ x))
  (n : s.parts → ℕ)
  (T : (c : s.parts) → Template c.val.R (Fin (n c)))

/-- Given affine coordinates on the original parameter space,
use any marked template on each stratum as a geometric format
computable from these original coordinates. -/
def format : Format where
  arity := r
  Stratum := s.parts
  A c := c.val.base
  x c := c.val.incl ∘ x
  separates := hx.comp s.bijective.injective
  dim := n
  family := T

variable {K : IntermediateField ℚ ℂ}

/-- In particular no promise of stratum identification is needed. -/
lemma exists_input (t : A →+* K) :
    ∃ p : (s.format x hx n T).Input K, p.coords = t ∘ x ∧
      p.t.comp p.stratum.val.incl = t := by
  obtain ⟨⟨c,t'⟩,rfl⟩ := s.bijective.surjective t
  exact ⟨⟨c,t'⟩,rfl,rfl⟩

end Stratification

namespace Markable

variable [Core] {X : Cell (SchFT A)} {i : ℤ}
variable {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ C] [Algebra.FiniteType ℚ C]

lemma fiber (h : Markable X i) {u : A →+* C} (x : Fiber X u) :
    Markable x.cell i := by
  obtain ⟨n,⟨r⟩⟩ := h
  obtain ⟨r',_⟩ := Core.frame_restrict r x
  exact ⟨n,⟨r'⟩⟩

lemma further {u : A →+* B} {x : Fiber X u} (h : Markable x.cell i)
    {v : A →+* C} (y : Fiber X v)
    (g : B →+* C) (e : g.comp u = v) :
    Markable y.cell i :=
  h.fiber (x.lift y g e)

end Markable

open Filter

/-- Convenience for finitely many choices of model. -/
lemma Spread.eventually_frame [Core] [Spread] {k : Type} [Field k] [CharZero k]
    (M : ModelQ k) (X : Cell (SchFT M)) (i : ℤ) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (y : Fiber X (ModelQ.into e)), Markable y.cell i := by
  obtain ⟨N,e,h⟩ := Spread.frame M X i
  filter_upwards [eventually_ge_atTop N] with L f
  intro _ y
  exact h.further y (ModelQ.into f) rfl

theorem Stratified.of_hypotheses [Core] [Spread] : Stratified := by
  intro A _ _ _ ι _ X i
  apply stratify
  intro k _ _ M f
  let x := fun j => Fiber.std (X j) f
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨N,e,h⟩ := ((eventually_ge_atTop M).and
    (eventually_all.mpr fun j => Spread.eventually_frame M (x j).cell (i j))).exists
  refine ⟨N,e,?_⟩
  intro c g eq j
  let y := Fiber.std (x j).cell (ModelQ.into e)
  have m : Markable ((x j).comp y).cell (i j) := h j e y
  exact m.further (Fiber.std _ _) g eq

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
