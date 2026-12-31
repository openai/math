module

public import OAI.NumberTheory.Langlands.CouplingAttainment
public import OAI.NumberTheory.Langlands.Ac.Quiver.Presentation
public import OAI.Probability.Langlands.Amal.Tuple
import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Ac.Quiver.Countable

/-! # Applying attainment to tuples -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open Probability.Langlands.Amal
open scoped Ac

abbrev tupleQuiver (Λ : Type) : Ac.Quiver :=
  ⟨Unit, Λ, fun _ => (), fun _ => ()⟩

abbrev tupleShape (Λ : Type) := (tupleQuiver Λ).free

abbrev dot (Λ : Type) := (tupleQuiver Λ).dot ()

variable {A B : Ac.{0}} {Λ : Type}

def asDiagram (x : Tuple Λ B) : AF (tupleShape Λ) B :=
  let Q := tupleQuiver Λ
  Q.walk (Q.obj (fun _ => x.obj) x.op)

def asTuple (F : AF (tupleShape Λ) B) : Tuple Λ B :=
  ⟨F (dot Λ), fun i => F.map ((tupleQuiver Λ).jump i)⟩

def readIso (F : AF (tupleShape Λ) B) : AI (asDiagram (asTuple F)) F :=
  (tupleQuiver Λ).lineIso (.refl _)

variable [Tensor A] [Abel A] [Measured A]

def tupleLaw (x : Tuple Λ A) : TLaw (tupleShape Λ) A :=
  own (asDiagram x)

theorem realizable_of_tuple_approx {L : TLaw (tupleShape Λ) A}
    (h : L ∈ closure (Set.range tupleLaw)) : Realizable L :=
  closure_minimal (by rintro _ ⟨x,rfl⟩; exact realizable_own _) isClosed_realizable h

variable (A Λ) in
/-- Conclusion of `neutral:attain` (uniqueness assertion here more generally
for any actual realizations). -/
structure TupleAttainment : Prop where
  existence {L : TLaw (tupleShape Λ) A} (hr : Realizable L) (mass : L.mass (dot Λ) = 1) :
    ∃ x : Tuple Λ A, len A x.obj = 1 ∧ tupleLaw x = L
  uniqueness {x y : Tuple Λ A} (h : tupleLaw x = tupleLaw y)
      (s : Finset Λ) {ε : ℝ} (he : 0 < ε) :
    ∃ (D : A) (e : IsoA (x.obj ⊗ₒ D) (y.obj ⊗ₒ D)), len A D = 1 ∧
      ∀ i ∈ s, (len A).rk (x.op i ▷ₐ D - (e.hom ≫ₐ y.op i ▷ₐ D ≫ₐ e.inv)) < ε

theorem Attains.tuple [Countable Λ] (ha : Attains A) : TupleAttainment A Λ := by
  classical
  let Q := tupleQuiver Λ
  let : Countable Q.Vertex := inferInstanceAs (Countable Unit)
  let : Countable Q.Edge := inferInstanceAs (Countable Λ)
  constructor
  · intro L hr mass
    obtain ⟨F,rfl⟩ := ha.realize hr
    rw [own_mass] at mass
    exact ⟨asTuple F,mass,observe_iso (readIso F) (.refl _)⟩
  intro x y h s ε he
  obtain ⟨D,e,w,k⟩ := ha.approx_iso h (s.image (fun i => ⟨_,_,Q.jump i⟩)) (ε/2) (half_pos he)
  let u : IsoA (x.obj ⊗ₒ D) (y.obj ⊗ₒ D) := e (dot Λ)
  refine ⟨D,u,w,fun i hi => ?_⟩
  rw [← (len A).rk_seq_monic _ u.hom_monic, Mor.sub_seq, Mor.seq_assoc u.hom,
    Mor.seq_assoc,u.inv_hom,Mor.seq_aid]
  exact (k (Q.jump i) (Finset.mem_image_of_mem _ hi)).trans_lt (half_lt_self he)

end OAI.NumberTheory.Langlands.Law

