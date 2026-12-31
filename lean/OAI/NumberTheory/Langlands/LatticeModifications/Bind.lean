module

public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook
public import OAI.NumberTheory.Langlands.TensorCoherence
import OAI.NumberTheory.Langlands.CohNat

/-!
# Binding books

`tensorBook X` is the book whose pages are finite tensor products of
objects `X i`. Multiplication is by coherent shuffle. In particular this
book is `Strong` on every inventory: valid, with invertible multiplication.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {α : Type} {N : Ac.{0}} [Tensor N]

/-- A book with invertible structure maps. -/
structure Book.Strong [DecidableEq α] (b : Book N α) (F : Finset α)
    : Prop extends b.Valid F where
  mul_iso {A B C} : CatWords A B C → C ⊆ F → (b.mul A B C).IsIso

namespace Binding

/-- A context presenting a finite set. -/
structure Full (A : Finset α) (X : Ctx α) : Prop where
  mem : ∀ i, X.lab i ∈ A
  onto : ∀ a ∈ A, ∃ i, X.lab i = a
  inj : Function.Injective X.lab

variable {A B C : Finset α} {X Y : Ctx α}

theorem full_one : Full (α := α) ∅ .one :=
  ⟨fun i => Empty.elim i, by simp, fun i => Empty.elim i⟩

theorem full_leaf (a : α) : Full {a} (.leaf a) :=
  ⟨fun _ => Finset.mem_singleton_self _,
    fun _ h => ⟨(), (Finset.mem_singleton.mp h).symm⟩, fun _ _ _ => rfl⟩

theorem Full.pair [DecidableEq α] (x : Full A X) (y : Full B Y) (h : CatWords A B C) :
    Full C (X.pair Y) where
  mem
    | .inl i => h.left (x.mem i)
    | .inr i => h.right (y.mem i)
  onto a ha := by
    rw [← h.eq, Finset.mem_union] at ha
    rcases ha with ha|ha
    · obtain ⟨i,e⟩ := x.onto a ha; exact ⟨.inl i, e⟩
    · obtain ⟨i,e⟩ := y.onto a ha; exact ⟨.inr i, e⟩
  inj := by
    have no (i j) : X.lab i ≠ Y.lab j :=
      fun hij => Finset.disjoint_left.mp h.disj (hij ▸ x.mem i) (y.mem j)
    rintro (i|i) (j|j) hij
    · exact congrArg Sum.inl (x.inj hij)
    · exact (no i j hij).elim
    · exact (no j i hij.symm).elim
    · exact congrArg Sum.inr (y.inj hij)

/-- The unique position isomorphism. -/
def Full.iso (x : Full A X) (y : Full A Y) : Ctx.Iso X Y :=
  let f i := (y.onto _ (x.mem i)).choose
  let g i := (x.onto _ (y.mem i)).choose
  have hf i : Y.lab (f i) = X.lab i := (y.onto _ (x.mem i)).choose_spec
  have hg i : X.lab (g i) = Y.lab i := (x.onto _ (y.mem i)).choose_spec
  ⟨⟨f, g, fun i => x.inj ((hg _).trans (hf i)), fun i => y.inj ((hf _).trans (hg i))⟩, hf⟩

theorem Full.unique (y : Full A Y) (f g : Ctx.Iso X Y) : f = g :=
  f.ext fun i => y.inj ((f.lab i).trans (g.lab i).symm)

theorem full_exists (A : Finset α) : ∃ X, Full A X := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨_, full_one⟩
  | @insert a B h ih =>
    obtain ⟨X,x⟩ := ih
    exact ⟨_, (full_leaf a).pair x ⟨by simpa using h, by simp⟩⟩

def ctx (A : Finset α) : Ctx α := (full_exists A).choose
theorem full (A : Finset α) : Full A (ctx A) := (full_exists A).choose_spec

def unit : Ctx.Iso .one (ctx (α := α) ∅) := full_one.iso (full ∅)
def leaf (a : α) : Ctx.Iso (.leaf a) (ctx {a}) := (full_leaf a).iso (full {a})
def merge [DecidableEq α] (h : CatWords A B C) :
    Ctx.Iso ((ctx A).pair (ctx B)) (ctx C) :=
  ((full A).pair (full B) h).iso (full C)

end Binding

variable [DecidableEq α]

open Binding

open Classical in
/-- The book of finite tensor products. -/
def tensorBook (X : α → N) : Book N α where
  v A := (ctx A).eval X
  unit := (unit.coh X).hom
  mul A B C := if h : CatWords A B C then ((merge h).coh X).hom else 0

namespace tensorBook

open Ctx.Iso

variable (X : α → N) {A B C : Finset α}

def one (a : α) : IsoA (X a) ((tensorBook X).v {a}) :=
  (leaf a).coh X

theorem unit_eq : (tensorBook X).unit = (unit.coh X).hom := rfl

theorem mul_eq (h : CatWords A B C) :
    (tensorBook X).mul A B C = ((merge h).coh X).hom :=
  dite_eq_left h

theorem strong (F : Finset α) : (tensorBook X).Strong F where
  unit_iso := (unit.coh X).hom_isIso
  mul_iso h _ := by rw [mul_eq _ h]; exact IsoA.hom_isIso _
  assoc {A B C D E H} ab dc bc ae _ := by
    rw [mul_eq _ ab, mul_eq _ dc, mul_eq _ bc, mul_eq _ ae]
    have t := congrArg (fun i => (Ctx.Iso.coh i X).hom) <|
      (full H).unique
        (((merge ab).pair (.refl _)).trans (merge dc))
        ((assoc _ _ _).trans (((Ctx.Iso.refl _).pair (merge bc)).trans (merge ae)))
    simp only [coh_trans, coh_pair, coh_refl, coh_assoc] at t
    exact t
  braid {A B C} h _ := by
    rw [mul_eq _ h, mul_eq _ h.symm]
    have t := congrArg (fun i => (Ctx.Iso.coh i X).hom) <|
      (full C).unique (merge h) ((braid _ _).trans (merge h.symm))
    simp only [coh_trans, coh_braid] at t
    exact t
  lunit {A} _ := by
    have h : CatWords ∅ A A := ⟨by simp, by simp⟩
    rw [mul_eq _ h]
    have t := congrArg (fun i => (Ctx.Iso.coh i X).hom) <|
      (full A).unique ((unit.pair (.refl _)).trans (merge h)) (lunit _)
    simp only [coh_trans, coh_pair, coh_refl, coh_lunit] at t
    exact t
  runit {A} _ := by
    have h : CatWords A ∅ A := ⟨by simp, by simp⟩
    rw [mul_eq _ h]
    have t := congrArg (fun i => (Ctx.Iso.coh i X).hom) <|
      (full A).unique (((Ctx.Iso.refl _).pair unit).trans (merge h)) (runit _)
    simp only [coh_trans, coh_pair, coh_refl, coh_runit] at t
    exact t

variable {X} {Y Z : α → N}

private theorem coh_congr_aux {s t : Shape} {x x' : s.pos → N} {y y' : t.pos → N}
    (e : Ctx.Iso ⟨s,x⟩ ⟨t,y⟩) (e' : Ctx.Iso ⟨s,x'⟩ ⟨t,y'⟩)
    (hx : x = x') (hy : y = y') (he : e.equiv = e'.equiv) :
    ArrowEq (e.coh id).hom (e'.coh id).hom := by
  cases hx; cases hy; cases e; cases e'; cases he; exact .rfl

omit [DecidableEq α] in
theorem coh_congr {s t : Ctx α} (e : Ctx.Iso s t)
    (h : ∀ i, X (t.lab i) = Y (t.lab i)) :
    ArrowEq (e.coh X).hom (e.coh Y).hom := by
  rw [← coh_relabel e X (fun x => x), ← coh_relabel e Y (fun y => y)]
  exact coh_congr_aux _ _ (funext fun i => by simpa [e.lab] using h (e i)) (funext h) rfl

theorem obj_congr (h : ∀ i ∈ A, X i = Y i) :
    (tensorBook X).v A = (tensorBook Y).v A :=
  congrArg (ctx A).shape.eval (funext fun i => h _ ((full A).mem i))

theorem agrees {F : Finset α} (h : ∀ i ∈ F, X i = Y i) :
    Book.Agrees F (tensorBook X) (tensorBook Y) where
  obj sub := obj_congr fun _ hi => h _ (sub hi)
  unit := coh_congr unit fun i => (Finset.notMem_empty _ ((full ∅).mem i)).elim
  mul t sub := by
    rw [mul_eq _ t, mul_eq _ t]
    exact coh_congr _ fun i => h _ (sub ((full _).mem i))

theorem one_congr {a : α} (h : X a = Y a) :
    ArrowEq (one X a).hom (one Y a).hom :=
  coh_congr (leaf a) fun i => by rwa [Finset.mem_singleton.mp ((full _).mem i)]

/-- Tensor a family of arrows. -/
def map (f : ∀ i, Mor (X i) (Y i)) (A : Finset α) :
    Mor ((tensorBook X).v A) ((tensorBook Y).v A) :=
  (ctx A).shape.map (fun i => f ((ctx A).lab i))

theorem map_aid (X : α → N) (A : Finset α) :
    map (fun i => aid (X i)) A = aid _ :=
  Shape.map_aid _ _

variable (f : ∀ i, Mor (X i) (Y i))

theorem map_seq (g : ∀ i, Mor (Y i) (Z i)) (A : Finset α) :
    map (fun i => f i ≫ₐ g i) A = map f A ≫ₐ map g A :=
  Shape.map_seq (ctx A).shape (fun i => f ((ctx A).lab i)) (fun i => g ((ctx A).lab i))

theorem unit_map :
    (tensorBook X).unit ≫ₐ map f ∅ = (tensorBook Y).unit :=
  (unit.coh_nat f).symm.trans (Mor.aid_seq _)

theorem mul_map (h : CatWords A B C) :
    (tensorBook X).mul A B C ≫ₐ map f C =
    map f A ⊗ₐ map f B ≫ₐ (tensorBook Y).mul A B C := by
  rw [mul_eq _ h, mul_eq _ h]; exact ((merge h).coh_nat f).symm

theorem one_map (a : α) :
    (one X a).hom ≫ₐ map f {a} = f a ≫ₐ (one Y a).hom :=
  ((leaf a).coh_nat f).symm

theorem shape_map_congr {s : Shape} {x x' y y' : s.pos → N}
    {f : ∀ i, Mor (x i) (y i)} {g : ∀ i, Mor (x' i) (y' i)}
    (h : ∀ i, ArrowEq (f i) (g i)) : ArrowEq (s.map f) (s.map g) := by
  cases funext (fun i => (h i).src)
  cases funext (fun i => (h i).tgt)
  cases funext (fun i => (h i).eq)
  exact .rfl

variable {f} in
theorem map_congr {X' Y' : α → N} {g : ∀ i, Mor (X' i) (Y' i)}
    (h : ∀ i ∈ A, ArrowEq (f i) (g i)) : ArrowEq (map f A) (map g A) :=
  shape_map_congr fun i => h _ ((full A).mem i)

end tensorBook

end OAI.NumberTheory.Langlands.LatticeModifications
