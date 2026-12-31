module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Chorus

/-!
# A phrase spanning an output quotient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

variable {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]
open scoped Matrix

/-- Designate a quotient target U → M killing V. -/
structure Fret (M : Type) [AddCommGroup M] [Module A M]
    (U V : Submodule A (ι → A)) where
  play : U →ₗ[A] M
  quiet (x : U) : (x : ι → A) ∈ V → play x = 0
  full : Function.Surjective play

def damper (p : ι → Prop) [DecidablePred p] : Matrix ι ι A :=
  Matrix.diagonal fun i => if p i then 0 else 1

structure Etch (p : ι → Prop) [DecidablePred p] (x : Matrix ι ι A)
    (U V : Submodule A (ι → A)) : Prop where
  sound : chorus x = U
  mute : chorus (x * damper p) = V

namespace Etch
variable {p : ι → Prop} [DecidablePred p]
  {x : Matrix ι ι A} {U V : Submodule A (ι → A)}
  (e : Etch p x U V)

omit [Fintype ι] [DecidableEq ι] in
def lift : (Subtype p → A) →ₗ[A] (ι → A) where
  toFun v i := if h : p i then v ⟨i,h⟩ else 0
  map_add' _ _ := by ext i; by_cases h : p i <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : p i <;> simp [h]

variable {M : Type} [AddCommGroup M] [Module A M] (q : Fret M U V)

def bend (e : Etch p x U V) (q : Fret M U V) : (ι → A) →ₗ[A] M :=
  q.play ∘ₗ (Matrix.toLin' x).codRestrict U (fun u => e.sound ▸ ⟨u,rfl⟩)

def pluck (e : Etch p x U V) (q : Fret M U V) : (Subtype p → A) →ₗ[A] M :=
  e.bend q ∘ₗ lift

lemma bend_eq {a b} (h : ∀ i, p i → a i = b i) :
    e.bend q a = e.bend q b := by
  rw [← sub_eq_zero, ← map_sub]
  apply q.quiet
  change x *ᵥ (a-b) ∈ V
  have m : damper p *ᵥ (a-b) = a-b := by
    ext i
    unfold damper
    rw [Matrix.mulVec_diagonal]
    by_cases g : p i
    · simp [g,h i g]
    · simp [g]
  rw [← e.mute]
  exact ⟨a-b,(Matrix.mulVec_mulVec ..).symm.trans (congrArg _ m)⟩

lemma pluck_eq (a : Subtype p → A) (b : ι → A) (h : ∀ i : Subtype p, a i = b i.val) :
    e.pluck q a = e.bend q b :=
  e.bend_eq q (fun i hi => by simpa [lift,hi] using h ⟨i,hi⟩)

lemma pluck_surjective : Function.Surjective (e.pluck q) := by
  intro m
  obtain ⟨⟨u,hu⟩,rfl⟩ := q.full m
  rw [← e.sound] at hu
  obtain ⟨b,rfl⟩ := hu
  exact ⟨b ∘ Subtype.val,e.pluck_eq q _ b (fun _ => rfl)⟩

variable {N : Type} [AddCommGroup N]

lemma natural [Module B N] {y : Matrix ι ι B} {U' V' : Submodule B (ι → B)}
    (e' : Etch p y U' V') (q' : Fret N U' V')
    (f : A →+* B) (hx : f.mapMatrix x = y) (g : M → N)
    (hg : ∀ u : U, ∀ v : U', f ∘ u.val = v.val → g (q.play u) = q'.play v)
    (a : Subtype p → A) :
    g (e.pluck q a) = e'.pluck q' (f ∘ a) := by
  apply hg
  change f ∘ (x *ᵥ lift a) = y *ᵥ lift _
  have : f ∘ (lift a) = lift (f ∘ a) := by
    ext i
    by_cases p : p i <;> simp [lift,p]
  rw [← hx, ← this]
  exact funext (f.map_mulVec _ _)

lemma act [Module A N] {y : Matrix ι ι A} {U' V' : Submodule A (ι → A)}
    (e' : Etch p y U' V') (q' : Fret N U' V')
    (θ : Matrix ι ι A) (hx : y * θ = x) (g : M → N)
    (hg : ∀ u : U, ∀ v : U', u.val = v.val → g (q.play u) = q'.play v)
    (a : Subtype p → A) :
    g (e.pluck q a) = e'.pluck q' ((θ.submatrix Subtype.val Subtype.val) *ᵥ a) := by
  have ha (i : Subtype p) :
      ((θ.submatrix Subtype.val Subtype.val) *ᵥ a) i = (θ *ᵥ lift a) i.val := by
    unfold Matrix.mulVec dotProduct
    rw [← Fintype.sum_subtype_add_sum_subtype p (fun j => θ i.val j * (lift a) j)]
    rw [Finset.sum_eq_zero (f := fun j : {i // ¬p i} => θ i.val j.val * (lift a) j.val)
      (fun j _ => by simp [lift,j.prop]), add_zero]
    exact Finset.sum_congr rfl fun j _ => by simp [lift,j.prop]
  rw [e'.pluck_eq q' _ _ ha]
  apply hg
  exact ((Matrix.mulVec_mulVec ..).trans (congrArg (fun z => z *ᵥ lift a) hx)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Etch
