module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Coset
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Edge

/-!
# Strings

Paper 4. A string is a chain of lattice modifications in the
given steps, with the initial lattice the twisted Frobenius of the final one.
Also record independent auxiliary panels.

Lattices are frame classes and steps are expressed as diagonal modifications
in adapted frames; this works over e.g. local rings of integral coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

namespace Step

/-- A modification of lattices in adapted frames. -/
def Modifies (s : Step n E) (z : Rˣ) (L M : Coset n E A R) : Prop :=
  ∃ x, Coset.mk A x = L ∧ Coset.mk A (x * s.diag z) = M

lemma modifies_mk (s : Step n E) (z : Rˣ) (x : Gauge n E R) (M : Coset n E A R) :
    s.Modifies z (Coset.mk A x) M ↔
      ∃ a, Coset.mk A (x * Gauge.map (algebraMap A R) a * s.diag z) = M := by
  constructor
  · rintro ⟨y, h, rfl⟩
    obtain ⟨a, rfl⟩ := Coset.mk_eq_mk.mp h.symm
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, Coset.mk_mul_map x a, rfl⟩

end Step

/-- Tag and Frobenius data for a given profile.
No assumption on the tags except invertibility in `R`. -/
@[ext] structure Tags (P : Profile n E) (A R : Type)
    [CommRing A] [CommRing R] [Algebra A R] where
  perm : E ≃ E
  frobA : A →+* A
  frob : R →+* R
  frob_algebraMap : ∀ a, frob (algebraMap A R a) = algebraMap A R (frobA a)
  tag : P.Panel → A
  unit : ∀ i, IsUnit (algebraMap A R (tag i))

namespace Tags

variable (D : Tags P A R)

def z (i : P.Panel) : Rˣ := (D.unit i).unit

@[simp] lemma z_val (i : P.Panel) :
    (D.z i).val = algebraMap A R (D.tag i) := rfl

abbrev FA : Gauge n E A →* Gauge n E A :=
  Gauge.shiftMap D.perm D.frobA

abbrev F : Gauge n E R →* Gauge n E R :=
  Gauge.shiftMap D.perm D.frob

lemma F_map (x : Gauge n E A) :
    D.F (Gauge.map (algebraMap A R) x) = Gauge.map (algebraMap A R) (D.FA x) :=
  Coset.shiftMap_map _ _ _ D.frob_algebraMap _

/-- Frobenius on lattices. -/
def twist : Coset n E A R → Coset n E A R :=
  Coset.shiftMap D.perm D.frobA D.frob D.frob_algebraMap

lemma twist_mk (x : Gauge n E R) :
    D.twist (Coset.mk A x) = Coset.mk A (D.F x) := rfl

lemma twist_smul (x : Gauge n E R) (L : Coset n E A R) :
    D.twist (x • L) = D.F x • D.twist L :=
  Coset.shiftMap_smul ..

/-- A string with possible auxiliary panels. -/
@[ext] structure String where
  lat : P.Vertex → Coset n E A R
  aux : (i : P.Aux) → Coset (P.dim i + 1) Unit A R
  start : lat 0 = D.twist (lat (Fin.last _))
  leg : ∀ i : P.Leg, (P.step (.inl i)).Modifies
    (D.z (.inl i)) (lat i.castSucc) (lat i.succ)
  auxMod : ∀ i : P.Aux, (P.step (.inr i)).Modifies
    (D.z (.inr i)) (Coset.mk A 1) (aux i)

namespace String

variable {D} (x : D.String)

/-- Incoming lattice at a panel. -/
def prev : (i : P.Panel) → Coset (P.size i) (P.Factors i) A R
  | .inl i => x.lat i.castSucc
  | .inr _ => Coset.mk A 1

/-- Outgoing lattice at a panel. -/
def post : (i : P.Panel) → Coset (P.size i) (P.Factors i) A R
  | .inl i => x.lat i.succ
  | .inr i => x.aux i

lemma modifies (i : P.Panel) :
    (P.step i).Modifies (D.z i) (x.prev i) (x.post i) := by
  cases i
  · exact x.leg _
  · exact x.auxMod _

end String
end Tags
end OAI.NumberTheory.Langlands.LatticeModifications
