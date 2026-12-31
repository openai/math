module

public import OAI.NumberTheory.Langlands.Tensor.Format

/-!
# Legs and rectangles

A rectangle has independent indices, not necessarily at distinct sites.
`Format.legs` expresses such a format. Every format fits in a rectangle
with one leg per chosen site, using `Format.Key` (keys at that site,
obtained by quotienting).
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Format

variable {X α β ι : Type}

/-- Independent legs placed at prescribed sites. -/
def legs {α : ι → Type} [Finite ι] (p : ι → X) : Format X (∀ i, α i) :=
  pi (fun i => single (p i))

section

variable {α : ι → Type} [Finite ι] (p : ι → X)

@[simp]
theorem legs_eqAt (x) (a b : ∀ i, α i) :
    (legs p).eqAt x a b ↔ ∀ i, p i = x → a i = b i := by
  simp only [legs, pi_eqAt, single_eqAt, eq_comm]

theorem isFull_legs : (legs (α := α) p).IsFull := by
  classical
  intro x a b
  refine ⟨(fun i => if p i = x then a i else b i), ?_, ?_⟩
  · exact (legs_eqAt ..).2 fun i e => ite_eq_left e
  · exact fun y h => (legs_eqAt ..).2 fun i e => ite_eq_right (e ▸ h)

end

variable (A : Format X α)

/-- Keys at a site. -/
def Key (x : X) : Type := Quotient ⟨A.eqAt x, A.equiv x⟩

/-- Key of a row. -/
def key (x : X) (a : α) : A.Key x :=
  Quotient.mk _ a

@[simp]
theorem key_eq (x a b) : A.key x a = A.key x b ↔ A.eqAt x a b :=
  Quotient.eq

theorem surjective_key (x : X) : Function.Surjective (A.key x) :=
  Quotient.mk_surjective

instance (x) [Finite α] : Finite (A.Key x) :=
  Finite.of_surjective _ (A.surjective_key x)

instance (x) [Nonempty α] : Nonempty (A.Key x) :=
  Nonempty.map (A.key x) inferInstance

instance (x) [IsEmpty α] : IsEmpty (A.Key x) :=
  ⟨fun k => (A.surjective_key x k).elim fun a => isEmptyElim a⟩

theorem subsingleton_key_iff (x) :
    Subsingleton (A.Key x) ↔ x ∉ A.support := by
  constructor
  · intro h hx
    obtain ⟨a,b,r⟩ := mem_support.mp hx
    exact r <| (A.key_eq ..).mp (h.elim _ _)
  · intro hx
    constructor
    intro a b
    obtain ⟨a,rfl⟩ := A.surjective_key x a
    obtain ⟨b,rfl⟩ := A.surjective_key x b
    exact (A.key_eq ..).mpr <| A.on_support hx a b

/-- Factor out through keys. -/
def byKey (x : X) (f : α → β) (h : ∀ a b, A.eqAt x a b → f a = f b) :
    A.Key x → β :=
  Quotient.lift f h

@[simp] theorem byKey_key (x : X) (f : α → β) (h) (a : α) :
    A.byKey x f h (A.key x a) = f a := rfl

/-- Encode a row in a rectangle of keys, at the sites specified by `p`.
There is one slot for each index in `ι`. -/
def code (p : ι → X) (a : α) : ∀ i, A.Key (p i) :=
  fun i => A.key (p i) a

@[simp]
theorem code_apply (p : ι → X) (a i) : A.code p a i = A.key (p i) a := rfl

theorem code_fmt [Finite ι] (p : ι → X) (hp : ∀ x ∈ A.support, x ∈ Set.range p)
    (x a b) : (legs p).eqAt x (A.code p a) (A.code p b) ↔ A.eqAt x a b := by
  simp only [legs_eqAt, code_apply, key_eq]
  constructor
  · intro h
    by_cases hx : x ∈ A.support
    · obtain ⟨i,rfl⟩ := hp x hx
      exact h i rfl
    · exact A.on_support hx a b
  · exact fun h _ e => e.symm ▸ h

theorem code_injective (p : ι → X) (hp : ∀ x ∈ A.support, x ∈ Set.range p) :
    Function.Injective (A.code p) := by
  intro a b h
  apply A.sep
  intro x
  by_cases hx : x ∈ A.support
  · obtain ⟨i,rfl⟩ := hp x hx
    exact (A.key_eq ..).mp <| congrFun h i
  · exact A.on_support hx a b

theorem IsFull.surjective_code {A : Format X α} (h : A.IsFull) [Nonempty α]
    (p : ι → X) (hp : Function.Injective p) : Function.Surjective (A.code p) := by
  classical
  intro b
  have : ∀ s : Finset X, ∃ a, ∀ i, p i ∈ s → A.code p a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary α, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨a, ha⟩ := ih
      by_cases hx : x ∈ Set.range p
      · obtain ⟨j,rfl⟩ := hx
        obtain ⟨aj,hj⟩ := A.surjective_key _ (b j)
        obtain ⟨c,hc,hc'⟩ := h (p j) aj a
        refine ⟨c, fun i hi => ?_⟩
        by_cases hij : p i = p j
        · cases hp hij
          exact ((A.key_eq ..).mpr hc).trans hj
        · exact ((A.key_eq ..).mpr (hc' _ hij)).trans
            (ha i ((Finset.mem_insert.mp hi).resolve_left hij))
      · exact ⟨a, fun i hi =>
          ha i ((Finset.mem_insert.mp hi).resolve_left fun e => hx ⟨i,e⟩)⟩
  obtain ⟨a, ha⟩ := this A.support
  refine ⟨a, funext fun i => ?_⟩
  by_cases hi : p i ∈ A.support
  · exact ha i hi
  · exact ((A.subsingleton_key_iff _).mpr hi).elim _ _

end OAI.NumberTheory.Langlands.Tensor.Format
