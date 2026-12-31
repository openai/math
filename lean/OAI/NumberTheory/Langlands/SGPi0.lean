module

public import OAI.NumberTheory.Langlands.SGBasic

/-!
# Connected components of a symmetric monoidal groupoid
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped SG
universe u v

namespace SG

variable {G : SG.{u,v}} {x y z : G}

def setoid (G : SG) : Setoid G where
  r x y := Nonempty (GA x y)
  iseqv := by
    constructor
    · intro x; exact ⟨.id x⟩
    · rintro x y ⟨f⟩; exact ⟨f.inv⟩
    · rintro x y z ⟨f⟩ ⟨g⟩; exact ⟨f ≫₉ g⟩

/-- Connected components. -/
def Pi0 (G : SG.{u,v}) : Type u := Quotient G.setoid

def cl (x : G) : G.Pi0 := Quotient.mk _ x

theorem cl_eq : cl x = cl y ↔ Nonempty (GA x y) :=
  ⟨Quotient.exact, @Quotient.sound _ G.setoid x y⟩
theorem _root_.OAI.NumberTheory.Langlands.GA.cl_eq (f : GA x y) : cl x = cl y := SG.cl_eq.mpr ⟨f⟩

namespace Pi0

@[elab_as_elim]
theorem induction {motive : G.Pi0 → Prop} (a : G.Pi0) (h : ∀ x, motive (cl x)) : motive a :=
  Quotient.ind h a

theorem exists_rep (a : G.Pi0) : ∃ x, cl x = a := by
  induction a using Pi0.induction
  exact ⟨_, rfl⟩

def rep (a : G.Pi0) : G := Classical.choose a.exists_rep

@[simp] theorem cl_rep (a : G.Pi0) : cl a.rep = a := Classical.choose_spec a.exists_rep

instance : One G.Pi0 := ⟨cl G.one⟩

instance : Mul G.Pi0 where
  mul := Quotient.lift₂ (fun x y => cl (x ⋄₉ y)) (by
    rintro x y x' y' ⟨f⟩ ⟨g⟩
    exact (f ⊗₉ g).cl_eq)

instance : CommMonoid G.Pi0 where
  one_mul a := by
    induction a using Pi0.induction
    exact (GA.lUnit _).cl_eq
  mul_one a := by
    induction a using Pi0.induction
    exact (GA.rUnit _).cl_eq
  mul_assoc a b c := by
    induction a using Pi0.induction
    induction b using Pi0.induction
    induction c using Pi0.induction
    exact (GA.assoc _ _ _).cl_eq
  mul_comm a b := by
    induction a using Pi0.induction
    induction b using Pi0.induction
    exact (GA.braid _ _).cl_eq

end Pi0

@[simp] theorem cl_one (G : SG) : cl G.one = 1 := rfl
@[simp] theorem cl_prod (x y : G) : cl (x ⋄₉ y) = cl x * cl y := rfl

end SG

namespace GA
open SG

variable {G : SG.{u,v}} {x y z : G}

/-- Equality gate. -/
def castEq (h : x = y) : GA x y := h ▸ id x

@[simp] theorem castEq_refl (x : G) : castEq (rfl : x = x) = id x := rfl
@[simp] theorem castEq_seq (h : x = y) (k : y = z) : castEq h ≫₉ castEq k = castEq (h.trans k) := by
  cases h; cases k; simp

def toRep (x : G) : GA x (cl x).rep :=
  Classical.choice (SG.cl_eq.mp ((cl x).cl_rep).symm)

/-- An arbitrary coherent family of gates between isomorphic objects. -/
def link (h : cl x = cl y) : GA x y :=
  toRep x ≫₉ castEq (congrArg Pi0.rep h) ≫₉ (toRep y).inv

@[simp] theorem link_refl (x : G) : link (rfl : cl x = cl x) = id x := by simp [link]

@[simp] theorem link_seq (h : cl x = cl y) (k : cl y = cl z) :
    link h ≫₉ link k = link (h.trans k) := by
  simp only [link, seq_assoc, inv_seq_assoc]
  rw [ra₉% castEq_seq]

@[simp] theorem inv_link (h : cl x = cl y) : (link h).inv = link h.symm :=
  inv_eq_of_seq_eq (by simp)

end GA

end OAI.NumberTheory.Langlands
