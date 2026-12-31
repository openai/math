module

public import OAI.NumberTheory.Langlands.Lab.Parts
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tensoring varying payloads

Adapted from `EN.Canvas` and `EN.TensPi`. Applies e.g.
to subobject lattices on physical registers, on top of an entropy
geometry. An index family of finite tensor factors in any given
coordinate decomposition (`Parts`) is packed by a purely formal
`Plan`, on all payloads at once. Each plan command tensors two values
or acts by a gate.

Associativity and permutation identities are handled by calculating
in a commutative monoid `Tiles`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab

variable {K : LabelKit}

/-- Payload on `Lab K`, lax symmetric monoidal into Types. -/
structure Weaver (D : Lab K → Type*) where
  act {A B} : Gate A B → D A → D B
  unit : D K.unit
  mul {A B} : D A → D B → D (A.prod B)
  act_refl {A} (x : D A) : act (.refl A) x = x
  act_trans {A B C} (e : Gate A B) (f : Gate B C) (x) :
    act (e.trans f) x = act f (act e x)
  act_prod {A B C D} (e : Gate A C) (f : Gate B D) (x y) :
    act (e.prod f) (mul x y) = mul (act e x) (act f y)
  act_assoc {A B C} (x : D A) (y : D B) (z : D C) :
    act (.assoc A B C) (mul (mul x y) z) = mul x (mul y z)
  act_swap {A B} (x : D A) (y : D B) :
    act (.swap A B) (mul x y) = mul y x
  act_unit {A} (x : D A) : act (.prodUnit A) (mul x unit) = x

namespace Weaver

variable {D : Lab K → Type*}
namespace Tiles

structure Raw (G : Weaver D) (I : Type*) where
  A : Lab K
  f : I → A
  x : D A


def rel (G : Weaver D) (I : Type*) : Setoid (Raw G I) where
  r u v := ∃ e : Gate u.A v.A, (∀ i, e (u.f i) = v.f i) ∧ G.act e u.x = v.x
  iseqv := {
    refl u := ⟨.refl _, fun _ => rfl, G.act_refl _⟩
    symm := by
      rintro u v ⟨e, h, h'⟩
      refine ⟨e.symm, fun i => by rw [← h i]; exact e.symm_apply_apply _, ?_⟩
      have he : e.trans e.symm = .refl _ := Gate.ext fun _ => e.symm_apply_apply _
      rw [← h']
      exact (G.act_trans ..).symm.trans ((congrArg (G.act · u.x) he).trans (G.act_refl _))
    trans := by
      rintro u v w ⟨e, h, h'⟩ ⟨d, k, k'⟩
      refine ⟨e.trans d, fun i => (congrArg d (h i)).trans (k i), ?_⟩
      exact (G.act_trans ..).trans ((congrArg (G.act d) h').trans k')
  }

end Tiles

/-- A coordinate G.tile with state, up to gates. -/
def Tiles (G : Weaver D) (I : Type*) := Quotient (Tiles.rel G I)

variable {G : Weaver D} {I : Type*} {A B : Lab K}

/-- Put a state on a coordinate in the canvas syntax. -/
def tile (G : Weaver D) (f : I → A) (x : D A) : Tiles G I :=
  Quotient.mk _ ⟨_, f, x⟩

lemma tile_eq_tile {f : I → A} {x : D A} {g : I → B} {y : D B} :
    G.tile f x = G.tile g y ↔ ∃ e : Gate A B, (∀ i, e (f i) = g i) ∧ G.act e x = y :=
  Quotient.eq


lemma tile_gen (f : I → A) (e : Gate A B) (x : D A) :
    G.tile f x = G.tile (fun i => e (f i)) (G.act e x) :=
  tile_eq_tile.mpr ⟨e, fun _ => rfl, rfl⟩

lemma tile_act (f : I → B) (e : Gate A B) (x : D A) :
    G.tile f (G.act e x) = G.tile (fun i => e.symm (f i)) x :=
  (tile_eq_tile.mpr ⟨e, fun _ => e.apply_symm_apply _, rfl⟩).symm

lemma tile_injective {f : I → A} (h : Function.Surjective f) :
    Function.Injective (G.tile (A := A) f) := by
  intro x y hxy
  obtain ⟨e, he, he'⟩ := tile_eq_tile.mp hxy
  have : e = .refl _ := Gate.ext (h.forall.mpr he)
  subst e
  exact (G.act_refl _).symm.trans he'

@[simp] lemma tile_id_eq {x y : D A} :
    G.tile id x = G.tile id y ↔ x = y :=
  (tile_injective Function.surjective_id).eq_iff

@[elab_as_elim, cases_eliminator]
lemma Tiles.ind {P : Tiles G I → Prop}
    (tile : ∀ A (f : I → A.carrier) (x : D A), P (G.tile f x)) (c) : P c :=
  Quotient.inductionOn c fun _ => tile _ _ _

instance : Mul (Tiles G I) where
  mul := Quotient.lift₂
    (fun u v => G.tile (fun i => (u.f i, v.f i)) (G.mul u.x v.x)) (by
      rintro u v w z ⟨e, h, h'⟩ ⟨d, k, k'⟩
      refine tile_eq_tile.mpr ⟨e.prod d, fun i => Prod.ext (h i) (k i), ?_⟩
      rw [← h', ← k']
      exact G.act_prod ..)

instance : One (Tiles G I) where
  one := G.tile (fun _ => ()) G.unit

lemma tile_mul (f : I → A) (x : D A) (g : I → B) (y : D B) :
    G.tile f x * G.tile g y = G.tile (fun i => (f i, g i)) (G.mul x y) := rfl

lemma tile_mulPayload (f : I → A × B) (x : D A) (y : D B) :
    G.tile f (G.mul x y) = G.tile (fun i => (f i).1) x * G.tile (fun i => (f i).2) y := rfl

lemma tile_unit_zero : G.tile (fun _ : I => ()) G.unit = 1 := rfl

instance : CommMonoid (Tiles G I) := by
  have h (a b : Tiles G I) : a * b = b * a := by
    cases a; cases b
    exact tile_eq_tile.mpr ⟨.swap .., fun _ => rfl, G.act_swap ..⟩
  have h1 (a : Tiles G I) : a * 1 = a := by
    cases a
    exact tile_eq_tile.mpr ⟨.prodUnit _, fun _ => rfl, G.act_unit ..⟩
  exact {
    mul_comm := h
    mul_one := h1
    one_mul := fun a => (h ..).trans (h1 a)
    mul_assoc := by
      intro a b c
      cases a; cases b; cases c
      exact tile_eq_tile.mpr ⟨.assoc .., fun _ => rfl, G.act_assoc ..⟩
  }

namespace Tiles

/-- Pull back the coordinates (no gate hypothesis needed). -/
def pre {J : Type*} (f : J → I) : Tiles G I →* Tiles G J where
  toFun := Quotient.lift
    (fun u => G.tile (fun j => u.f (f j)) u.x) (by
      rintro u v ⟨e, h, h'⟩
      exact tile_eq_tile.mpr ⟨e, fun _ => h _, h'⟩)
  map_one' := rfl
  map_mul' := by intro a b; cases a; cases b; rfl

@[simp] lemma pre_tile {J : Type*} (f : J → I) (g : I → A) (x : D A) :
    pre f (G.tile g x) = G.tile (fun j => g (f j)) x := rfl

@[simp] lemma pre_id (c : Tiles G I) : pre id c = c := by cases c; rfl

lemma pre_pre {J L : Type*} (f : J → I) (g : L → J) (c : Tiles G I) :
    pre g (pre f c) = pre (fun l => f (g l)) c := by cases c; rfl
end Tiles

variable {ι : Type*}

/-- Pure tensor syntax with finset multidegree and coordinate action.
The finset says which inputs it uses; the last parameter is the function
from input coordinates to the output label. -/
inductive Plan (A : ι → Lab K) :
    Finset ι → (L : Lab K) → ((∀ i, A i) → L) → Type _ where
  | nil : Plan A ∅ K.unit (fun _ => ())
  | cons {s L f} (i : ι) (hi : i ∉ s) (tail : Plan A s L f) :
      Plan A (s.cons i hi) ((A i).prod L) (fun a => (a i, f a))
  | via {s L L' f} (e : Gate L L') (sub : Plan A s L f) :
      Plan A s L' (fun a => e (f a))

variable {Y : ι → Lab K} {s : Finset ι} {L : Lab K} {f : (∀ i, Y i) → L}

private lemma planNE [DecidableEq ι] (h : Parts.Build Y s L f) :
    Nonempty (Plan Y s L f) := by
  induction h with
  | nil => exact ⟨.nil⟩
  | cons hi _ ih =>
    obtain ⟨p⟩ := ih
    rw [← Finset.cons_eq_insert _ _ hi]
    exact ⟨.cons _ hi p⟩

def run (G : Weaver D) (x : ∀ i, D (Y i)) {s L f} : Plan Y s L f → D L
  | .nil => G.unit
  | .cons i _ tail => G.mul (x i) (G.run x tail)
  | .via e sub => G.act e (G.run x sub)

lemma tile_run (G : Weaver D) (x : ∀ i, D (Y i)) (p : Plan Y s L f) :
    G.tile f (G.run x p) = ∏ i ∈ s, G.tile (fun t => t i) (x i) := by
  induction p with
  | nil => rw [run,Finset.prod_empty]; rfl
  | cons _ _ _ ih => rw [run,Finset.prod_cons, ← ih]; rfl
  | via e _ ih => rw [run,← ih]; exact (tile_gen _ e _).symm

variable [Fintype ι]

lemma hasPlan (p : Parts L Y) : Nonempty (Plan Y Finset.univ L p.equiv.symm) := by
  classical
  obtain ⟨B, f, hf⟩ := Parts.Build.exists_pack Y Finset.univ
  let e : Gate L B :=
    ⟨p.equiv.trans (Equiv.ofBijective f hf.bijective),
      (hf.isMap_iff L p.equiv).mpr (fun i _ => p.isMap i)⟩
  obtain ⟨q⟩ := planNE hf
  have h : ⇑p.equiv.symm = fun a => e.symm (f a) := by
    ext a
    apply e.injective
    rw [e.apply_symm_apply]
    exact congrArg f (p.equiv.apply_symm_apply a)
  rw [h]
  exact ⟨.via _ q⟩

def plan (p : Parts L Y) := (hasPlan p).some

def weave (G : Weaver D) (p : Parts L Y) (x : ∀ i, D (Y i)) : D L :=
  G.run x (plan p)

lemma tile_weave (G : Weaver D) (p : Parts L Y) (x : ∀ i, D (Y i)) (f : I → L) :
    G.tile f (G.weave p x) = ∏ i, G.tile (fun t => p.get i (f t)) (x i) := by
  have h := congrArg (Tiles.pre (p.equiv ∘ f)) (G.tile_run x (plan p))
  simp only [map_prod,Tiles.pre_tile,Function.comp_apply,Equiv.symm_apply_apply] at h
  exact h

section
variable {E : Lab K → Type*} {H : Weaver E}

/-- Induct to prove a binary predicate, potentially finset dependent. -/
lemma weave_induct₂
    (G : Weaver D) (H : Weaver E)
    (p : Parts L Y) (x : ∀ i, D (Y i)) (y : ∀ i, E (Y i))
    (P : Finset ι → ∀ {B}, D B → E B → Prop)
    (unit : P ∅ G.unit H.unit)
    (cons : ∀ i {s : Finset ι} (hi : i ∉ s) {B} {a : D B} {b}, P s a b →
      P (s.cons i hi) (G.mul (x i) a) (H.mul (y i) b))
    (gate : ∀ {s A B} (e : Gate A B) {a b}, P s a b → P s (G.act e a) (H.act e b)) :
    P Finset.univ (G.weave p x) (H.weave p y) := by
  suffices h : ∀ s B f (q : Plan Y s B f), P s (G.run x q) (H.run y q) from
    h _ _ _ (plan p)
  intro s B f q
  induction q with
  | nil => simpa [run]
  | cons _ hi _ ih => rw [run,run]; exact cons _ hi ih
  | via _ _ ih => rw [run,run]; exact gate _ ih

lemma weave_induct
    (G : Weaver D) (p : Parts L Y) (x : ∀ i, D (Y i))
    (P : Finset ι → ∀ {B}, D B → Prop)
    (unit : P ∅ G.unit)
    (cons : ∀ i {s : Finset ι} (hi : i ∉ s) {B} {a : D B}, P s a →
      P (s.cons i hi) (G.mul (x i) a))
    (gate : ∀ {s A B} (e : Gate A B) {a}, P s a → P s (G.act e a)) :
    P Finset.univ (G.weave p x) :=
  weave_induct₂ G G p x x (fun s _ a _ => P s a) unit
    (fun i _ hi _ _ _ h => cons i hi h) (fun e _ _ h => gate e h)

lemma weave_map
    (G : Weaver D) (H : Weaver E) (F : ∀ {B}, D B → E B)
    (unit : F G.unit = H.unit)
    (mul : ∀ {A B} (x : D A) (y : D B), F (G.mul x y) = H.mul (F x) (F y))
    (gate : ∀ {A B} (e : Gate A B) (x), F (G.act e x) = H.act e (F x))
    (p : Parts L Y) (x : ∀ i, D (Y i)) :
    F (G.weave p x) = H.weave p (fun i => F (x i)) := by
  refine weave_induct₂ G H p x _ (fun _ _ a b => F a = b) unit ?_ ?_
  · intros; rw [mul]; congr 1
  · intros; rw [gate]; congr 1
end

end Weaver

end OAI.NumberTheory.Langlands.LatticeModifications
