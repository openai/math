module

public import OAI.NumberTheory.Transcendence.Geo.Log.Prelog
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Presentations for modules of differential forms

`Diff P`, for `P : Prelog A`, specifies what sort of differential forms
we are considering. In addition to the standard Kähler and log relations,
it can require:

* vanishing of d on specified scalars, and dlog on specified monoid elements;
* specified chain rules in finitely many variables (admitting symmetric
  second derivatives).

These suffice for relative, analytic, and PD situations, retaining
a simple generators-and-relations description and enabling one construction
of the de Rham complex. The presentation need not be saturated.

`D.Omega` is the actual `A`-module. Its universal property, in semilinear form,
is `IsDeriv.lift` and `omega_ext`.
Functoriality: `D.Allows E φ` is the condition that a pre-log ring map
`φ` respects the relations (in the resulting module); it gives `.omegaMap`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

@[expose] public section

variable {A : Type*} [CommRing A]

/-- Extra relations for a theory of differential forms. -/
@[ext]
structure Diff (P : Prelog A) where
  const : A → Prop
  logConst : P.M → Prop
  /-- Impose `d u = ∑ du i • d (x i)`. -/
  chain (n : ℕ) (u : A) (x du : Fin n → A) : Prop
  dd {n u x du} : chain n u x du →
    ∃ h : Fin n → Fin n → A, (∀ i j, h i j = h j i) ∧ ∀ i, chain n (du i) x (h i)

end

namespace Diff

variable {A : Type u} [CommRing A] {P : Prelog.{u,v} A}
variable {B C : Type*} [CommRing B] [CommRing C] {f : A →+* B}
variable {N : Type*} [AddCommGroup N] [Module B N]
variable (D : Diff P)

public structure IsDeriv (f : A →+* B) (δ : A → N) (τ : P.M → N) : Prop where
  add (x y) : δ (x+y) = δ x + δ y
  mul (x y) : δ (x*y) = f x • δ y + f y • δ x
  log_mul (x y) : τ (x*y) = τ x + τ y
  α (x) : δ (P.α x) = f (P.α x) • τ x
  const {x} : D.const x → δ x = 0
  logConst {x} : D.logConst x → τ x = 0
  chain {n u x du} : D.chain n u x du → δ u = ∑ i, f (du i) • δ (x i)

/- Module presentation -/
variable (P) in
private abbrev Free := A ⊕ P.M →₀ A

private def X (x : A) : Free P := Finsupp.single (.inl x) 1
private def L (x : P.M) : Free P := Finsupp.single (.inr x) 1

private inductive Rel : Free P → Free P → Prop
  | add (x y) : Rel (X (x+y)) (X x + X y)
  | mul (x y) : Rel (X (x*y)) (x • X y + y • X x)
  | log_mul (x y) : Rel (L (x*y)) (L x + L y)
  | alpha (x) : Rel (X (P.α x)) (P.α x • L x)
  | const {x} (h : D.const x) : Rel (X x) 0
  | logConst {x} (h : D.logConst x) : Rel (L x) 0
  | chain {n u x du} (h : D.chain n u x du) : Rel (X u) (∑ i, du i • X (x i))

private def submodule : Submodule A (Free P) :=
  Submodule.span A {z | ∃ x y, D.Rel x y ∧ z = x - y}

private lemma criterion (g : Free P →ₛₗ[f] N) :
    D.submodule ≤ g.ker ↔ D.IsDeriv f (fun x => g (X x)) (fun x => g (L x)) := by
  simp only [submodule, Submodule.span_le, Set.subset_def, Set.mem_ofPred, forall_exists_index,
    and_imp, SetLike.mem_coe, LinearMap.mem_ker]
  constructor
  · intro h
    have t {x y} (r : D.Rel x y) : g x = g y := by rw [← sub_eq_zero, ← map_sub]; exact h _ _ _ r rfl
    exact {
      add _ _ := by rw [t (.add ..), map_add]
      mul _ _ := by rw [t (.mul ..), map_add, g.map_smulₛₗ, g.map_smulₛₗ]
      log_mul _ _ := by rw [t (.log_mul ..), map_add]
      α _ := by rw [t (.alpha ..), g.map_smulₛₗ]
      const a := (t (.const a)).trans (map_zero _)
      logConst a := (t (.logConst a)).trans (map_zero _)
      chain a := by rw [t (.chain a), map_sum]; simp only [g.map_smulₛₗ]
    }
  · rintro h _ x y r rfl
    rw [map_sub, sub_eq_zero]
    cases r <;> simp only [map_add, g.map_smulₛₗ, map_zero, map_sum]
    · exact h.add _ _
    · exact h.mul _ _
    · exact h.log_mul _ _
    · exact h.α _
    case const a => exact h.const a
    case logConst a => exact h.logConst a
    case chain a => exact h.chain a

/- Packaging trick to have an abstract type and instances in the public interface. -/
public structure OmegaPack (A : Type*) [CommRing A] where
  carrier : Type v
  [add : AddCommGroup carrier]
  [smul : Module A carrier]

public def omegaPack : OmegaPack A where
  carrier := Free P ⧸ D.submodule

/-- Module of differential forms. -/
@[expose] public def Omega : Type (max u v) := D.omegaPack.carrier

public instance : AddCommGroup D.Omega := D.omegaPack.add

public instance : Module A D.Omega := D.omegaPack.smul

private def proj : Free P →ₗ[A] D.Omega := D.submodule.mkQ

private lemma proj_isDeriv :
    D.IsDeriv (RingHom.id A) (fun x => D.proj (X x)) (fun x => D.proj (L x)) :=
  (D.criterion D.proj).mp (le_of_eq D.submodule.ker_mkQ.symm)

public def dx : A →+ D.Omega :=
  AddMonoidHom.mk' (fun x => D.proj (X x)) D.proj_isDeriv.add

public def dlog (x : P.M) : D.Omega := D.proj (L x)

public lemma isDeriv : D.IsDeriv (RingHom.id A) D.dx D.dlog := D.proj_isDeriv

variable {D} {δ : A → N} {τ : P.M → N}
private def freeLift (f : A →+* B) (δ : A → N) (τ : P.M → N) : Free P →ₛₗ[f] N :=
  Finsupp.lsum ℕ fun i => {
    toFun := fun a => f a • Sum.elim δ τ i
    map_add' := by intros; rw [map_add, add_smul]
    map_smul' := by intros; rw [smul_eq_mul, map_mul, mul_smul] }

private lemma freeLift_X (x) : freeLift f δ τ (X x) = δ x := by
  rw [freeLift, X, Finsupp.lsum_single]; simp

private lemma freeLift_L (x) : freeLift f δ τ (L x) = τ x := by
  rw [freeLift, L, Finsupp.lsum_single]; simp

public def IsDeriv.lift (h : D.IsDeriv f δ τ) : D.Omega →ₛₗ[f] N :=
  D.submodule.liftQ (freeLift f δ τ) <| (D.criterion _).mpr <| by
    simpa only [freeLift_X, freeLift_L]

@[simp] public lemma IsDeriv.lift_dx (h : D.IsDeriv f δ τ) (x) :
    h.lift (D.dx x) = δ x :=
  freeLift_X (f := f) (τ := τ) x

@[simp] public lemma IsDeriv.lift_dlog (h : D.IsDeriv f δ τ) (x) :
    h.lift (D.dlog x) = τ x :=
  freeLift_L (f := f) (δ := δ) x
@[expose] public section

@[elab_as_elim]
lemma omega_induction {p : D.Omega → Prop} (w : D.Omega)
    (dx : ∀ x, p (D.dx x)) (dlog : ∀ x, p (D.dlog x))
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : A) x, p x → p (a • x)) : p w := by
  have surj : Function.Surjective D.proj := D.submodule.mkQ_surjective
  obtain ⟨w, rfl⟩ := surj w
  induction w using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using dx 0
  | add _ _ h k => rw [map_add]; exact add _ _ h k
  | single i a =>
    rw [← Finsupp.smul_single_one, map_smul]
    apply smul
    cases i
    case inl x => exact dx x
    case inr x => exact dlog x

lemma omega_ext {g g' : D.Omega →ₛₗ[f] N}
    (dx : ∀ x, g (D.dx x) = g' (D.dx x))
    (dlog : ∀ x, g (D.dlog x) = g' (D.dlog x)) : g = g' := by
  refine LinearMap.ext fun w => omega_induction w dx dlog ?_ ?_
  · intro _ _ h k; rw [map_add, map_add, h, k]
  · intro _ _ h; rw [g.map_smulₛₗ, g'.map_smulₛₗ, h]

namespace IsDeriv

variable (h : D.IsDeriv f δ τ)

include h

lemma zero : δ 0 = 0 := by simpa using h.add 0 0

lemma one : δ 1 = 0 := by simpa using h.mul 1 1

lemma log_one : τ 1 = 0 := by simpa using h.log_mul 1 1

lemma map {N' : Type*} [AddCommGroup N'] [Module C N'] {g : B →+* C} (l : N →ₛₗ[g] N') :
    D.IsDeriv (g.comp f) (fun x => l (δ x)) (fun x => l (τ x)) where
  add _ _ := by rw [h.add, map_add]
  mul _ _ := by rw [h.mul, map_add, l.map_smulₛₗ, l.map_smulₛₗ]; rfl
  log_mul _ _ := by rw [h.log_mul, map_add]
  α _ := by rw [h.α, l.map_smulₛₗ]; rfl
  const a := by rw [h.const a, map_zero]
  logConst a := by rw [h.logConst a, map_zero]
  chain a := by rw [h.chain a, map_sum]; simp only [l.map_smulₛₗ, RingHom.comp_apply]

end IsDeriv

lemma isDeriv_of_map (l : D.Omega →ₛₗ[f] N)
    (dx : ∀ x, l (D.dx x) = δ x)
    (dlog : ∀ x, l (D.dlog x) = τ x) :
    D.IsDeriv f δ τ := by
  rw [← funext dx, ← funext dlog]
  exact D.isDeriv.map l

variable (D)

@[simp] lemma dx_one : D.dx 1 = 0 := D.isDeriv.one

lemma dx_mul (x y) : D.dx (x*y) = x • D.dx y + y • D.dx x :=
  D.isDeriv.mul ..

lemma dlog_mul (x y) : D.dlog (x*y) = D.dlog x + D.dlog y :=
  D.isDeriv.log_mul ..

@[simp] lemma dlog_one : D.dlog 1 = 0 := D.isDeriv.log_one

lemma dx_α (x) : D.dx (P.α x) = P.α x • D.dlog x := D.isDeriv.α ..

lemma dx_chain {n u x du} (a : D.chain n u x du) :
    D.dx u = ∑ i, du i • D.dx (x i) :=
  D.isDeriv.chain a

lemma dx_const {x} (a : D.const x) : D.dx x = 0 := D.isDeriv.const a

lemma dlog_const {x} (a : D.logConst x) : D.dlog x = 0 := D.isDeriv.logConst a

variable {Q : Prelog B} {R : Prelog C} {g : B →+* C}

/-- The given hom respects the relations. -/
structure Allows (E : Diff Q) (φ : P.Hom Q f) : Prop where
  const {x} : D.const x → E.dx (f x) = 0
  logConst {x} : D.logConst x → E.dlog (φ.map x) = 0
  chain {n u x du} : D.chain n u x du → E.dx (f u) = ∑ i, f (du i) • E.dx (f (x i))

variable {D} {E : Diff Q} {φ : P.Hom Q f} {F : Diff R} {ψ : Q.Hom R g}

namespace Allows

lemma isDeriv (h : D.Allows E φ) :
    D.IsDeriv f (fun x => E.dx (f x)) (fun x => E.dlog (φ.map x)) where
  add _ _ := by rw [map_add, map_add]
  mul _ _ := by rw [map_mul, dx_mul]
  log_mul _ _ := by rw [map_mul, dlog_mul]
  α _ := by rw [← φ.comm, dx_α]
  const := h.const
  logConst := h.logConst
  chain := h.chain

def omegaMap (h : D.Allows E φ) : D.Omega →ₛₗ[f] E.Omega := h.isDeriv.lift

@[simp] lemma omegaMap_dx (h : D.Allows E φ) (x) :
    h.omegaMap (D.dx x) = E.dx (f x) :=
  h.isDeriv.lift_dx x

@[simp] lemma omegaMap_dlog (h : D.Allows E φ) (x) :
    h.omegaMap (D.dlog x) = E.dlog (φ.map x) :=
  h.isDeriv.lift_dlog x

lemma of_map (l : D.Omega →ₛₗ[f] E.Omega)
    (dx : ∀ x, l (D.dx x) = E.dx (f x))
    (dlog : ∀ x, l (D.dlog x) = E.dlog (φ.map x)) : D.Allows E φ := by
  have d := isDeriv_of_map (δ := fun x => E.dx (f x)) (τ := fun x => E.dlog (φ.map x)) l dx dlog
  exact ⟨d.const, d.logConst, d.chain⟩

lemma of_raw
    (c : ∀ x, D.const x → E.const (f x))
    (l : ∀ x, D.logConst x → E.logConst (φ.map x))
    (ch : ∀ n u x du, D.chain n u x du → E.chain n (f u) (f ∘ x) (f ∘ du)) :
    D.Allows E φ where
  const a := E.dx_const (c _ a)
  logConst a := E.dlog_const (l _ a)
  chain a := E.dx_chain (ch _ _ _ _ a)

lemma id (D : Diff P) : D.Allows D (.id _) where
  const := D.dx_const
  logConst := D.dlog_const
  chain := D.dx_chain

@[simp] lemma omegaMap_id : (id D).omegaMap = LinearMap.id :=
  omega_ext (fun _ => omegaMap_dx ..) (fun _ => omegaMap_dlog ..)

lemma comp (k : E.Allows F ψ) (h : D.Allows E φ) : D.Allows F (ψ.comp φ) :=
  letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  of_map (k.omegaMap.comp h.omegaMap)
    (by intro; rw [LinearMap.comp_apply, omegaMap_dx, omegaMap_dx]; rfl)
    (by intro; rw [LinearMap.comp_apply, omegaMap_dlog, omegaMap_dlog]; rfl)

lemma omegaMap_comp (k : E.Allows F ψ) (h : D.Allows E φ) (x) :
    (k.comp h).omegaMap x = k.omegaMap (h.omegaMap x) := by
  let : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  have e : (k.comp h).omegaMap = k.omegaMap.comp h.omegaMap :=
    omega_ext
      (by intro; rw [omegaMap_dx, LinearMap.comp_apply, omegaMap_dx, omegaMap_dx]; rfl)
      (by intro; rw [omegaMap_dlog, LinearMap.comp_apply, omegaMap_dlog, omegaMap_dlog]; rfl)
  rw [e]; rfl

lemma omegaMap_congr (h : D.Allows E φ) {f' : A →+* B} {φ' : P.Hom Q f'}
    (h' : D.Allows E φ') (e : f = f') (e' : φ.map = φ'.map) (x) :
    h.omegaMap x = h'.omegaMap x := by
  cases e; cases Prelog.Hom.ext e'; rfl

end Allows

lemma IsDeriv.comp {N' : Type*} [AddCommGroup N'] [Module C N']
    {δ' : B → N'} {τ' : Q.M → N'} (d : E.IsDeriv g δ' τ') (h : D.Allows E φ) :
    D.IsDeriv (g.comp f) (fun x => δ' (f x)) (fun x => τ' (φ.map x)) :=
  letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  isDeriv_of_map (d.lift.comp h.omegaMap) (by simp) (by simp)

/-! ## Basic presentations -/

/-- Just constants, no chain rules. -/
def constants (P : Prelog A) (c : A → Prop) (l : P.M → Prop) : Diff P where
  const := c
  logConst := l
  chain _ _ _ _ := False
  dd h := h.elim

lemma allows_constants {c : A → Prop} {l : P.M → Prop}
    (dx : ∀ x, c x → E.dx (f x) = 0)
    (dlog : ∀ x, l x → E.dlog (φ.map x) = 0) :
    (constants P c l).Allows E φ :=
  ⟨dx _, dlog _, False.elim⟩

/-- Absolute pre-log differentials (no extra relations). -/
def abs (P : Prelog A) : Diff P := constants P (fun _ => False) (fun _ => False)

lemma allows_abs (E : Diff Q) (φ : P.Hom Q f) : (abs P).Allows E φ :=
  allows_constants (fun _ => False.elim) (fun _ => False.elim)

/-- Differentials over a base ring. -/
def over (Q : Prelog B) (f : A →+* B) : Diff Q :=
  constants Q (Set.range f) (fun _ => False)

/-- Relative pre-log differentials. -/
def rel (φ : P.Hom Q f) : Diff Q :=
  constants Q (Set.range f) (Set.range φ.map)

@[simp] lemma over_dx (Q : Prelog B) (f : A →+* B) (x) :
    (over Q f).dx (f x) = 0 :=
  dx_const _ ⟨x,rfl⟩

@[simp] lemma rel_dx (φ : P.Hom Q f) (x) :
    (rel φ).dx (f x) = 0 :=
  dx_const _ ⟨x,rfl⟩

@[simp] lemma rel_dlog (φ : P.Hom Q f) (x) :
    (rel φ).dlog (φ.map x) = 0 :=
  dlog_const _ ⟨x,rfl⟩

lemma allows_over (dx : ∀ x, F.dx (g (f x)) = 0) :
    (over Q f).Allows F ψ :=
  allows_constants (by rintro _ ⟨x,rfl⟩; exact dx _) (fun _ => False.elim)

lemma allows_rel (dx : ∀ x, F.dx (g (f x)) = 0)
    (dlog : ∀ x, F.dlog (ψ.map (φ.map x)) = 0) :
    (rel φ).Allows F ψ :=
  allows_constants (by rintro _ ⟨x,rfl⟩; exact dx _) (by rintro _ ⟨x,rfl⟩; exact dlog _)

/-- Combine two sets of relations. -/
def join (D D' : Diff P) : Diff P where
  const x := D.const x ∨ D'.const x
  logConst x := D.logConst x ∨ D'.logConst x
  chain n u x du := D.chain n u x du ∨ D'.chain n u x du
  dd := by
    rintro _ _ _ _ (h|h)
    · obtain ⟨g,e,t⟩ := D.dd h
      exact ⟨g,e,fun i => .inl (t i)⟩
    · obtain ⟨g,e,t⟩ := D'.dd h
      exact ⟨g,e,fun i => .inr (t i)⟩

lemma join_left (D D' : Diff P) : D.Allows (D.join D') (.id _) :=
  .of_raw (fun _ h => .inl h) (fun _ h => .inl h) (fun _ _ _ _ h => .inl h)

lemma join_right (D D' : Diff P) : D'.Allows (D.join D') (.id _) :=
  .of_raw (fun _ h => .inr h) (fun _ h => .inr h) (fun _ _ _ _ h => .inr h)

lemma allows_join {D' : Diff P} (h : D.Allows E φ) (h' : D'.Allows E φ) :
    (D.join D').Allows E φ where
  const a := Or.elim a h.const h'.const
  logConst a := Or.elim a h.logConst h'.logConst
  chain a := Or.elim a h.chain h'.chain

lemma Allows.join {D' : Diff P} {E' : Diff Q} (h : D.Allows E φ) (h' : D'.Allows E' φ) :
    (D.join D').Allows (E.join E') φ :=
  allows_join ((join_left E E').comp h) ((join_right E E').comp h')

end

end Diff

end OAI.NumberTheory.Transcendence
