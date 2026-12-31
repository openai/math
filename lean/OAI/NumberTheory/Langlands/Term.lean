module

public import OAI.NumberTheory.Langlands.ModelA.Pair
public import OAI.NumberTheory.Langlands.Charts.Witness

/-!
# Term model for full-rank PP formulas

We consider formulas built from charts by linear operations: impose homogeneous equations
and take output coordinates. The equation row and output row are positive and the joint
projection onto them is split. Equality is semantic. This syntax differs from
the project-wide PP predicate systems in that the latter support *all*
linear operations (including arbitrary images), which would not in general yield
finite volume here; thus we use the shared chase tools at the level `ModelA`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

/-- A model of the chart theory: a group interpreting each ambient object and
a subgroup interpreting each chart; row witnesses within grades are respected. -/
structure Model (V : H.Volume) extends ModelA.{u,u} C where
  interp {A : Row C} : H A → AddSubgroup (El A.obj)
  respects {A B : Row C} (s : A.Same B) {x : H A} {y : H B} {f} :
    V.W x f y → ∀ {v}, v ∈ interp x → act f v ∈ interp y

namespace Model

variable (M : V.Model)

theorem interp_mono {x y : H A} (w : V.W x (aid _) y) :
    M.interp x ≤ M.interp y :=
  fun _ h => by simpa using M.respects .rfl w h

theorem interp_eq {x y : H A} (w : V.W.Iso x (.refl _) y) :
    M.interp x = M.interp y :=
  le_antisymm (M.interp_mono w.1) (M.interp_mono w.2)

@[simp] theorem pair_interp_sum (h : A.Same B) (x : H A) (y : H B)
    (a : M.El A.obj) (b : M.El B.obj) :
    M.pair a b ∈ M.interp (H.sum h x y) ↔ a ∈ M.interp x ∧ b ∈ M.interp y := by
  constructor
  · intro hab
    simpa [Row.obj_sum] using And.intro
      (M.respects h.left.symm (V.theory.fst h x y) hab)
      (M.respects h.right.symm (V.theory.snd h x y) hab)
  · rintro ⟨ha, hb⟩
    exact add_mem (M.respects h.left (V.theory.inl h x y) ha)
      (M.respects h.right (V.theory.inr h x y) hb)

end Model

/-- A presentation. -/
structure Pres (_V : H.Volume) (A : Row C) where
  src : Row C
  eqn : Row C
  x : H src
  same : eqn.Same A
  π : src.Proj same.sum

namespace Pres

variable (p : V.Pres A)

def equation : p.src.Proj p.eqn := p.π.seq (.fst p.same)
def out : p.src.Proj A := p.π.seq (.snd p.same)

def has (M : V.Model) (a : M.El A.obj) : Prop :=
  ∃ v ∈ M.interp p.x, M.act p.π.hom v = M.pair 0 a

theorem has_iff (M : V.Model) (a : M.El A.obj) :
    p.has M a ↔ ∃ v ∈ M.interp p.x, M.act p.equation.hom v = 0 ∧ M.act p.out.hom v = a := by
  simp [has, equation, out, Row.Proj.seq, Row.Proj.fst, Row.Proj.snd, Row.obj_sum, M.bip_eq]

theorem zero_has (M : V.Model) : p.has M 0 :=
  ⟨0, zero_mem _, by simp⟩

theorem add_has {M : V.Model} {a a'} : p.has M a → p.has M a' → p.has M (a + a') := by
  rintro ⟨v,hv,h⟩ ⟨w,hw,h'⟩
  refine ⟨v+w, add_mem hv hw, ?_⟩
  rw [map_add, h, h', M.pair_add_pair, add_zero]

theorem neg_has {M : V.Model} {a} : p.has M a → p.has M (-a) := by
  rintro ⟨v,hv,h⟩
  refine ⟨-v, neg_mem hv, ?_⟩
  rw [map_neg, h, M.neg_pair, neg_zero]

end Pres

def Term (V : H.Volume) (A : Row C) : Type u :=
  Quot (fun p q : V.Pres A => ∀ M a, p.has M a ↔ q.has M a)

def Pres.term (p : V.Pres A) : V.Term A := Quot.mk _ p

namespace Term

def has (x : V.Term A) (M : V.Model) (a : M.El A.obj) : Prop :=
  Quot.lift (fun p : V.Pres A => p.has M a) (fun _ _ h => propext (h _ _)) x

theorem exists_rep (x : V.Term A) : ∃ p : V.Pres A, p.term = x := Quot.exists_rep x

def rep (x : V.Term A) : V.Pres A := x.exists_rep.choose

@[simp] theorem term_rep (x : V.Term A) : x.rep.term = x := x.exists_rep.choose_spec

theorem has_term (p : V.Pres A) (M : V.Model) (a) : p.term.has M a ↔ p.has M a := Iff.rfl

@[simp] theorem has_rep (x : V.Term A) (M : V.Model) (a) :
    x.rep.has M a ↔ x.has M a := by rw [← has_term, term_rep]

theorem ext {x y : V.Term A} (h : ∀ M a, x.has M a ↔ y.has M a) : x = y := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact Quot.sound h

theorem eq_iff (x y : V.Term A) : x = y ↔ ∀ M a, x.has M a ↔ y.has M a :=
  ⟨by rintro rfl; intros; rfl, ext⟩

instance : PartialOrder (V.Term A) where
  le x y := ∀ ⦃M a⦄, x.has M a → y.has M a
  le_refl _ := fun _ _ => id
  le_trans _ _ _ h k := fun _ _ m => k (h m)
  le_antisymm _ _ h k := ext fun _ _ => ⟨fun m => h m, fun m => k m⟩

theorem le_iff (x y : V.Term A) : x ≤ y ↔ ∀ M a, x.has M a → y.has M a := Iff.rfl

theorem has_mono {x y : V.Term A} (h : x ≤ y) {M : V.Model} {a} :
    x.has M a → y.has M a := fun m => h m

@[simp] theorem zero_has (x : V.Term A) (M : V.Model) : x.has M 0 :=
  (has_rep ..).mp (x.rep.zero_has M)

theorem add_has (x : V.Term A) {M : V.Model} {a a'} :
    x.has M a → x.has M a' → x.has M (a + a') := by
  simpa using x.rep.add_has (M := M) (a := a) (a' := a')

theorem neg_has (x : V.Term A) {M : V.Model} {a} :
    x.has M a → x.has M (-a) := by
  simpa using x.rep.neg_has (M := M) (a := a)

theorem sub_has (x : V.Term A) {M : V.Model} {a a'} (h : x.has M a) (k : x.has M a') :
    x.has M (a - a') := by rw [sub_eq_add_neg]; exact x.add_has h (x.neg_has k)

@[simp] theorem has_neg (x : V.Term A) (M : V.Model) (a) : x.has M (-a) ↔ x.has M a :=
  ⟨fun h => neg_neg a ▸ x.neg_has h, x.neg_has⟩

/-- Subgroup in a model. -/
def interp (x : V.Term A) (M : V.Model) : AddSubgroup (M.El A.obj) where
  carrier := {a | x.has M a}
  zero_mem' := x.zero_has M
  add_mem' := x.add_has
  neg_mem' := x.neg_has

@[simp] theorem mem_interp (x : V.Term A) (M : V.Model) (a) :
    a ∈ x.interp M ↔ x.has M a := Iff.rfl

end Term

end OAI.NumberTheory.Langlands.Charts.Volume

namespace OAI.NumberTheory.Langlands

/-- Simp set for element chases in the recovery proof. Use `simp only [rc_chase, pp_chase]`. -/
register_simp_attr rc_chase

end OAI.NumberTheory.Langlands
