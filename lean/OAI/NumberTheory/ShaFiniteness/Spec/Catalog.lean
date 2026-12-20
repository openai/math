module

public import OAI.NumberTheory.ShaFiniteness.Spec.Keys
public import OAI.NumberTheory.ShaFiniteness.Spec.Timing
public import OAI.NumberTheory.ShaFiniteness.Spec.Table
import OAI.NumberTheory.ShaFiniteness.Seed.Often

/-!
# Simultaneous requests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


open OAI.NumberTheory.RankCircuits EC Real Filter Seed

variable {E : Geo} {u : Param}

def targetHeight : Requests u → ℝ
  | .inl _ => u.P ^ 2 / (u.D : ℝ)^2
  | .inr _ => u.X ^ 20 * √u.X

structure Catalog (E : Geo) (u : Param) where
  T : Twist E
  killed : T.Killed T.period
  L : Requests u → Amb
  [nf : ∀ i, NumberField (L i)]
  point : Requests u → Pt
  defined (i) : (T.scale (scale i)).Defined (L i) (point i)
  bound (i) : height E (point i) ≤ targetHeight i
  code : Encoding u

attribute [instance] Catalog.nf

def Rates (p : Nat.Primes) (T : Twist E) (L : Amb) [NumberField L] (P : Pt) :
    Requests u → Prop
  | .inl _ => Often L (1 - (u.P ^ 200)⁻¹)
      (fun e : Pad p => ∃ x : u.Γ, Stamp e T P x)
  | .inr j => ∀ ℓ, Often L (u.X ^ 40)⁻¹ (fun e : Pad p => Stamp e T P (j.shift ℓ))

def Catalog.Rated (C : Catalog E u) (p : Nat.Primes) : Prop :=
  ∀ i, Rates p (C.T.scale (scale i)) (C.L i) (C.point i) i

def Supplied (E : Geo) (S : Finset Nat.Primes) (u : Param) : Prop :=
  ∀ (p : Nat.Primes) (T : Twist E), Timing S u p T.period → T.Killed T.period →
    ∃ C : Catalog E u, C.Rated p ∧ ∀ i, Source E S u p (C.L i)


lemma supplied (approx : Approx) {S} (hS : Suitable E S) :
    ∀ᶠ u in large, Supplied E S u := by
  filter_upwards [approx E S hS.good] with u hu p T h k
  have get (i : Requests u) :
      ∃ (L : Amb) (_ : NumberField L) (P : Pt),
        Fine E S u p (T.scale (scale i)) L P ∧
        height E P ≤ targetHeight i ∧
        Rates p (T.scale (scale i)) L P i := by
    have hh := hu p _ _ (h.input T rfl k i)
    cases i with
    | inl i =>
      obtain ⟨L,_,P,f,b,a⟩ := hh.1
      refine ⟨L,inferInstance,P,f,b,a.imp le_rfl ?_⟩
      rintro e ⟨τ,hτ,he⟩
      obtain ⟨x,hx⟩ := Grid.ofPair.surjective ⟨_,hτ⟩
      refine ⟨x,?_⟩
      rwa [Stamp, red_eq, show mark x = τ from congrArg Subtype.val hx]
    | inr j =>
      obtain ⟨L,_,P,f,b,a,c⟩ := hh.2 _ (mark_grid j.τ)
      refine ⟨L,inferInstance,P,f,b,?_⟩
      rintro (_|_)
      · simpa only [Stamp, Job.shift, Bool.false_eq_true, ↓reduceIte, map_zero, red_eq_zero]
          using a
      · simpa only [Stamp, red_eq, Job.shift, ↓reduceIte] using c
  choose L nf P f b a using get
  exact ⟨⟨T,k,L,P,fun i => (f i).defined,b,(encoding u).some⟩, a,
    fun i => ⟨(f i).grid,(f i).unram,(f i).logdeg,(f i).disc,(f i).exc⟩⟩

end OAI.NumberTheory.ShaFiniteness.Spec
