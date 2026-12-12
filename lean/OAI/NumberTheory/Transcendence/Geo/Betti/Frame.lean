module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Cochains represented on generators, and their chains

A frame `F` is a functor in coefficients `A ↦ F.cochain A` (a cochain
complex) together with an identification degreewise with all functions
from a set of generators `F.gen i` to `A`.

This allows constructing a chain complex for `F` automatically: terms are
`F.gen i →₀ A`; mapping this out to `B` represents cochains with
coefficients in `A →+ B`. So we transpose the differential simply using
Yoneda; there are no finiteness conditions to check. Similarly any natural
map of cochains induces a chain map in the other direction.

We provide both orientations of the degrees:
* Natural orientation, degree i chains are `F.gen i →₀ A`.
  Boundary operator `F.boundary (h : i + 1 = j)`.
* As `F.chain A : Cx`, degrees negated. `F.chainEq i (h : i + j = 0)`
  identifies the term in cohomological degree j with `F.gen i →₀ A`.

This file provides the additive adjunction with `A →+ B`. See elsewhere
for duality over fields.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Betti

/-- A cochain complex functor in coefficients, represented degreewise. -/
structure Frame where
  cochain (A : Type) [AddCommGroup A] : Cx.{0}
  post {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    cochain A ⟶ₖ cochain B
  gen : ℤ → Type
  eval {A : Type} [AddCommGroup A] {i : ℤ} : (cochain A).E i ≃+ (gen i → A)
  eval_post {A B : Type} [AddCommGroup A] [AddCommGroup B] {i : ℤ} (f : A →+ B)
      (x : (cochain A).E i) (s : gen i) :
    eval ((post f).f i x) s = f (eval x s)

namespace Frame

attribute [simp] eval_post

variable (F : Frame) {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {i j k : ℤ}

lemma eval_ext {x y : (F.cochain A).E i} (h : ∀ s, F.eval x s = F.eval y s) : x = y :=
  F.eval.injective (funext h)

@[simp] lemma post_id : F.post (AddMonoidHom.id A) = Cx.Hom.id _ := by
  ext
  apply eval_ext
  simp

@[simp] lemma post_comp (g : B →+ C) (f : A →+ B) :
    F.post (g.comp f) = (F.post g).comp (F.post f) := by
  ext
  apply eval_ext
  simp

@[simp] lemma post_zero : F.post (0 : A →+ B) = 0 := by
  ext
  apply eval_ext
  simp

@[simp] lemma post_add (f g : A →+ B) : F.post (f + g) = F.post f + F.post g := by
  ext
  apply eval_ext
  simp

/-! ## Category of frames -/

/-- A map of frames: transformation on cochains in the opposite direction. -/
structure Hom (F G : Frame) where
  pull (A : Type) [AddCommGroup A] : G.cochain A ⟶ₖ F.cochain A
  naturality {A B : Type} [AddCommGroup A] [AddCommGroup B] (g : A →+ B) :
    (F.post g).comp (pull A) = (pull B).comp (G.post g)

section

variable {F} {G H : Frame}

lemma Hom.pull_injective : Function.Injective (fun f : Hom F G => @f.pull) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

lemma Hom.ext {f g : Hom F G} (h : ∀ A [AddCommGroup A], f.pull A = g.pull A) : f = g :=
  Hom.pull_injective (by funext A a; exact h A)

instance : Category Frame where
  Hom := Hom
  id F :=
    { pull := fun _ _ => Cx.Hom.id _
      naturality := fun _ => rfl }
  comp f g :=
    { pull := fun A _ => (f.pull A).comp (g.pull A)
      naturality := fun h => by
        rw [← Cx.Hom.comp_assoc, f.naturality, Cx.Hom.comp_assoc, g.naturality]
        rfl }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] lemma hom_ext {f g : F ⟶ G} (h : ∀ A [AddCommGroup A], f.pull A = g.pull A) :
    f = g := Hom.ext h

@[simp] lemma id_pull : Hom.pull (𝟙 F) A = Cx.Hom.id _ := rfl

@[simp] lemma comp_pull (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).pull A = (f.pull A).comp (g.pull A) := rfl

lemma Hom.post_pull (f : F ⟶ G) (g : A →+ B) (x : (G.cochain A).E i) :
    (F.post g).f i ((f.pull A).f i x) = (f.pull B).f i ((G.post g).f i x) :=
  congrArg (fun h : _ ⟶ₖ _ => h.f i x) (f.naturality g)

end

/-! ## Chains and the evaluation adjunction -/

/-- Cochains with values in `A →+ B` identify with additive maps from
chains with coefficients in `A` to `B`. -/
def adj : (F.cochain (A →+ B)).E i ≃+ ((F.gen i →₀ A) →+ B) :=
  F.eval.trans Finsupp.liftAddHom

@[simp] lemma adj_single (x : (F.cochain (A →+ B)).E i) (s : F.gen i) (a : A) :
    F.adj x (.single s a) = F.eval x s a :=
  Finsupp.liftAddHom_apply_single ..

lemma adj_ext {c d : F.gen i →₀ A}
    (h : ∀ (B : Type) [AddCommGroup B] (x : (F.cochain (A →+ B)).E i),
      F.adj x c = F.adj x d) : c = d := by
  simpa using h _ (F.adj.symm (AddMonoidHom.id _))

lemma adj_post (f : B →+ C) (x : (F.cochain (A →+ B)).E i) (c : F.gen i →₀ A) :
    F.adj ((F.post (AddMonoidHom.compHom f)).f i x) c = f (F.adj x c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => simp [h, g]
  | single => rw [adj_single, eval_post, adj_single]; rfl

/-- Change of coefficients on chains. -/
def coeff (f : A →+ B) : (F.gen i →₀ A) →+ F.gen i →₀ B :=
  Finsupp.mapRange.addMonoidHom f

@[simp] lemma coeff_single (f : A →+ B) (s : F.gen i) (a : A) :
    F.coeff f (.single s a) = .single s (f a) := by simp [coeff]

@[simp] lemma coeff_apply (f : A →+ B) (c : F.gen i →₀ A) (s : F.gen i) :
    F.coeff f c s = f (c s) := rfl

lemma adj_coeff (f : A →+ B) (x : (F.cochain (B →+ C)).E i) (c : F.gen i →₀ A) :
    F.adj x (F.coeff f c) = F.adj ((F.post (AddMonoidHom.compHom' f)).f i x) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => simp [h, g]
  | single => rw [coeff_single, adj_single, adj_single, eval_post]; rfl

/-- Universal cochain: corresponds to identity under adjunction. -/
def universal (A : Type) [AddCommGroup A] (i : ℤ) :
    (F.cochain (A →+ F.gen i →₀ A)).E i :=
  F.adj.symm (AddMonoidHom.id _)

@[simp] lemma adj_universal : F.adj (F.universal A i) = AddMonoidHom.id _ :=
  F.adj.apply_symm_apply _

@[simp] lemma eval_universal (s : F.gen i) (a : A) :
    F.eval (F.universal A i) s a = Finsupp.single s a := by
  rw [← adj_single, adj_universal]
  rfl

@[simp] lemma post_universal (x : (F.cochain (A →+ B)).E i) :
    (F.post (AddMonoidHom.compHom (F.adj x))).f i (F.universal A i) = x := by
  apply F.adj.injective
  exact AddMonoidHom.ext fun c => by rw [adj_post, adj_universal]; rfl

/-! ## Boundary operator -/

/-- The boundary operator with coefficients in A. -/
def boundary (h : i + 1 = j) : (F.gen j →₀ A) →+ F.gen i →₀ A :=
  F.adj ((F.cochain _).d h (F.universal A i))

lemma adj_boundary (h : i + 1 = j) (x : (F.cochain (A →+ B)).E i) (c : F.gen j →₀ A) :
    F.adj x (F.boundary h c) = F.adj ((F.cochain _).d h x) c := by
  rw [boundary, ← adj_post, ← Cx.Hom.comm, post_universal]

lemma boundary_single (h : i + 1 = j) (s : F.gen j) (a : A) :
    F.boundary h (.single s a) =
      F.eval ((F.cochain _).d h (F.universal A i)) s a :=
  F.adj_single _ _ _

@[simp] lemma boundary_boundary (h : i + 1 = j) (g : j + 1 = k) (c : F.gen k →₀ A) :
    F.boundary h (F.boundary g c) = 0 := by
  apply F.adj_ext
  simp [adj_boundary]

lemma boundary_coeff (h : i + 1 = j) (f : A →+ B) (c : F.gen j →₀ A) :
    F.boundary h (F.coeff f c) = F.coeff f (F.boundary h c) := by
  apply F.adj_ext
  simp [adj_boundary, adj_coeff]

/-! ## Pushforward on chains -/

namespace Hom

variable {F} {G H : Frame}

/-- The pushforward on chains with coefficients in A. -/
def push (f : F ⟶ G) : (F.gen i →₀ A) →+ G.gen i →₀ A :=
  F.adj ((f.pull _).f i (G.universal A i))

lemma adj_push (f : F ⟶ G) (x : (G.cochain (A →+ B)).E i) (c : F.gen i →₀ A) :
    G.adj x (f.push c) = F.adj ((f.pull _).f i x) c := by
  rw [push, ← adj_post, post_pull, post_universal]

lemma push_single (f : F ⟶ G) (s : F.gen i) (a : A) :
    f.push (.single s a) = F.eval ((f.pull _).f i (G.universal A i)) s a :=
  F.adj_single _ _ _

@[simp] lemma id_push (c : F.gen i →₀ A) : push (𝟙 F) c = c := by
  apply F.adj_ext
  simp [adj_push]

@[simp] lemma comp_push (f : F ⟶ G) (g : G ⟶ H) (c : F.gen i →₀ A) :
    (f ≫ g).push c = g.push (f.push c) := by
  apply H.adj_ext
  simp [adj_push]

lemma boundary_push (f : F ⟶ G) (h : i + 1 = j) (c : F.gen j →₀ A) :
    G.boundary h (f.push c) = f.push (F.boundary h c) := by
  apply G.adj_ext
  simp [adj_boundary, adj_push]

lemma coeff_push (f : F ⟶ G) (g : A →+ B) (c : F.gen i →₀ A) :
    G.coeff g (f.push c) = f.push (F.coeff g c) := by
  apply G.adj_ext
  simp [adj_coeff, adj_push, post_pull]

end Hom

/-! ## Chain complex, in cohomological indexing -/

/-- Chains with coefficients in A, with degrees negated.
No sign is applied to the boundary operator. -/
@[implicit_reducible] def chain (A : Type) [AddCommGroup A] : Cx where
  E i := .of (F.gen (-i) →₀ A)
  d h := F.boundary (by omega)
  d_d _ _ _ := F.boundary_boundary ..

def chainEq (i : ℤ) (h : i + j = 0) : (F.chain A).E j ≃+ (F.gen i →₀ A) := by
  obtain rfl : i = -j := by omega
  exact AddEquiv.refl _

lemma chainEq_d {l : ℤ} (g : i + 1 = j) (h : i + l = 0) (e : k + 1 = l)
    (c : (F.chain A).E k) :
    F.chainEq i h ((F.chain A).d e c) =
      F.boundary g (F.chainEq j (by omega) c) := by
  obtain rfl : i = -l := by omega
  obtain rfl : j = -k := by omega
  rfl

lemma d_chainEq_symm {l : ℤ} (g : i + 1 = j) (h : j + k = 0) (e : k + 1 = l)
    (c : F.gen j →₀ A) :
    (F.chain A).d e ((F.chainEq j h).symm c) =
      (F.chainEq i (by omega)).symm (F.boundary g c) := by
  obtain rfl : i = -l := by omega
  obtain rfl : j = -k := by omega
  rfl


lemma chain_cycle_iff (g : i + 1 = j) (h : j + k = 0) (c : (F.chain A).E k) :
    (F.chain A).Cycle c ↔ F.boundary g (F.chainEq j h c) = 0 := by
  rw [Cx.Cycle, ← chainEq_d (l := k+1) _ g (by omega) rfl]
  simp

def chainPost (g : A →+ B) : F.chain A ⟶ₖ F.chain B where
  f _ := F.coeff g
  comm _ _ := F.boundary_coeff ..

@[simp] lemma chainEq_chainPost (g : A →+ B) (h : i + j = 0) (c : (F.chain A).E j) :
    F.chainEq i h ((F.chainPost g).f j c) = F.coeff g (F.chainEq i h c) := by
  obtain rfl : i = -j := by omega
  rfl

@[simp] lemma chainPost_id : F.chainPost (AddMonoidHom.id A) = Cx.Hom.id _ := by
  ext j c
  exact Finsupp.ext fun _ => rfl

@[simp] lemma chainPost_comp (f : B →+ C) (g : A →+ B) :
    F.chainPost (f.comp g) = (F.chainPost f).comp (F.chainPost g) := by
  ext j c
  exact Finsupp.ext fun _ => rfl

namespace Hom

variable {F} {G H : Frame}

def chainMap (f : F ⟶ G) (A : Type) [AddCommGroup A] : F.chain A ⟶ₖ G.chain A where
  f _ := f.push
  comm _ _ := f.boundary_push ..

@[simp] lemma chainEq_chainMap (f : F ⟶ G) (h : i + j = 0) (c : (F.chain A).E j) :
    G.chainEq i h ((f.chainMap A).f j c) = f.push (F.chainEq i h c) := by
  obtain rfl : i = -j := by omega
  rfl

@[simp] lemma id_chainMap : chainMap (𝟙 F) A = Cx.Hom.id _ :=
  Cx.Hom.ext fun _ c => id_push c

@[simp] lemma comp_chainMap (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).chainMap A = (g.chainMap A).comp (f.chainMap A) :=
  Cx.Hom.ext fun _ c => comp_push f g c

lemma chainPost_chainMap (f : F ⟶ G) (g : A →+ B) :
    (G.chainPost g).comp (f.chainMap A) = (f.chainMap B).comp (F.chainPost g) :=
  Cx.Hom.ext fun _ c => f.coeff_push g c

end Hom

/-! ## Evaluation pairing -/

section

variable (p : A →+ B →+ C)

/-- Evaluation via an arbitrary bi-additive pairing on coefficients.
Cochain argument first. -/
def pair : (F.cochain A).E i →+ (F.gen i →₀ B) →+ C :=
  F.adj.toAddMonoidHom.comp ((F.post p).f i)

@[simp] lemma pair_single (x : (F.cochain A).E i) (s : F.gen i) (b : B) :
    F.pair p x (.single s b) = p (F.eval x s) b := by
  rw [pair, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, adj_single, eval_post]

lemma pair_boundary (h : i + 1 = j) (x : (F.cochain A).E i) (c : F.gen j →₀ B) :
    F.pair p x (F.boundary h c) = F.pair p ((F.cochain A).d h x) c := by
  simp [pair, adj_boundary]

lemma pair_push {F G : Frame} (f : F ⟶ G) (x : (G.cochain A).E i) (c : F.gen i →₀ B) :
    G.pair p x (f.push c) = F.pair p ((f.pull A).f i x) c := by
  simp [pair, Hom.adj_push, Hom.post_pull]

lemma pair_boundary_zero (h : i + 1 = j) {x : (F.cochain A).E i} (hx : (F.cochain A).Cycle x)
    (c : F.gen j →₀ B) : F.pair p x (F.boundary h c) = 0 := by
  simp [pair_boundary, hx.d_zero]

end

/-! ## Positive indexing: cycles and their classes -/

def IsCycle (c : F.gen i →₀ A) : Prop :=
  F.boundary (sub_add_cancel i 1) c = 0

lemma isCycle_iff (h : i + 1 = j) (c : F.gen j →₀ A) :
    F.IsCycle c ↔ F.boundary h c = 0 := by
  obtain rfl : i = j - 1 := by omega
  rfl

@[simp] lemma isCycle_chainEq (h : i + j = 0) (c : (F.chain A).E j) :
    F.IsCycle (F.chainEq i h c) ↔ (F.chain A).Cycle c :=
  (F.chain_cycle_iff (sub_add_cancel i 1) h c).symm

@[simp] lemma cycle_chainEq_symm (h : i + j = 0) (c : F.gen i →₀ A) :
    (F.chain A).Cycle ((F.chainEq i h).symm c) ↔ F.IsCycle c := by
  rw [← F.isCycle_chainEq h, AddEquiv.apply_symm_apply]

@[simp] lemma isCycle_zero : F.IsCycle (0 : F.gen i →₀ A) := map_zero _

@[simp] lemma isCycle_boundary (h : i + 1 = j) (c : F.gen j →₀ A) :
    F.IsCycle (F.boundary h c) := F.boundary_boundary ..

namespace IsCycle

variable {F}

lemma boundary_zero {c : F.gen j →₀ A} (hc : F.IsCycle c) (h : i + 1 = j) :
    F.boundary h c = 0 := (F.isCycle_iff h c).mp hc

variable {c d : F.gen i →₀ A}

@[simp] lemma add (hc : F.IsCycle c) (hd : F.IsCycle d) : F.IsCycle (c + d) := by
  simp [IsCycle, hc.boundary_zero, hd.boundary_zero]

@[simp] lemma neg (hc : F.IsCycle c) : F.IsCycle (-c) := by
  simp [IsCycle, hc.boundary_zero]

@[simp] lemma coeff (hc : F.IsCycle c) (f : A →+ B) : F.IsCycle (F.coeff f c) := by
  simp [IsCycle, boundary_coeff, hc.boundary_zero]

@[simp] lemma push (hc : F.IsCycle c) {G : Frame} (f : F ⟶ G) : G.IsCycle (f.push c) := by
  simp [IsCycle, Hom.boundary_push, hc.boundary_zero]

end IsCycle

/-- Class in homology of a cycle. -/
def cycleClass (h : i + j = 0) (c : F.gen i →₀ A) : (F.chain A).H j :=
  (F.chain A).cl ((F.chainEq i h).symm c)

@[simp] lemma cycleClass_chainEq (h : i + j = 0) (c : (F.chain A).E j) :
    F.cycleClass h (F.chainEq i h c) = (F.chain A).cl c := by simp [cycleClass]

lemma cycleClass_surj (h : i + j = 0) (a : (F.chain A).H j) :
    ∃ c, F.IsCycle c ∧ F.cycleClass h c = a := by
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj a
  exact ⟨F.chainEq i h c, (F.isCycle_chainEq h _).mpr hc, F.cycleClass_chainEq h c⟩

@[simp] lemma cycleClass_zero (h : i + j = 0) :
    F.cycleClass h (0 : F.gen i →₀ A) = 0 := by simp [cycleClass]

@[simp] lemma cycleClass_add (h : i + j = 0) {c d : F.gen i →₀ A}
    (hc : F.IsCycle c) (hd : F.IsCycle d) :
    F.cycleClass h (c + d) = F.cycleClass h c + F.cycleClass h d := by
  simp [cycleClass, hc, hd]

lemma cycleClass_eq_zero (h : i + j = 0) (g : i + 1 = k)
    {c : F.gen i →₀ A} (hc : F.IsCycle c) :
    F.cycleClass h c = 0 ↔ ∃ d, F.boundary g d = c := by
  obtain rfl : i = -j := by omega
  obtain rfl : k = -(j - 1) := by omega
  exact Cx.cl_eq_zero ((F.cycle_chainEq_symm h c).mpr hc)

@[simp] lemma chainPost_cycleClass (f : A →+ B) (h : i + j = 0)
    {c : F.gen i →₀ A} (hc : F.IsCycle c) :
    (F.chainPost f).H j (F.cycleClass h c) = F.cycleClass h (F.coeff f c) := by
  obtain rfl : i = -j := by omega
  exact Cx.Hom.H_cl _ ((F.cycle_chainEq_symm h c).mpr hc)

@[simp] lemma Hom.chainMap_cycleClass {F G : Frame} (f : F ⟶ G) (h : i + j = 0)
    {c : F.gen i →₀ A} (hc : F.IsCycle c) :
    (f.chainMap A).H j (F.cycleClass h c) = G.cycleClass h (f.push c) := by
  obtain rfl : i = -j := by omega
  exact Cx.Hom.H_cl _ ((F.cycle_chainEq_symm h c).mpr hc)

/-! ## Evaluation descends to (co)homology -/

variable (p : A →+ B →+ C)

lemma pair_bdry_zero {x : (F.cochain A).E i} (hx : (F.cochain A).Bdry x)
    {c : F.gen i →₀ B} (hc : F.IsCycle c) : F.pair p x c = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [← pair_boundary, hc.boundary_zero, map_zero]

/-- Evaluate cohomology classes on a cycle. Totalized by zero on non-cycles. -/
def cycleEval (c : F.gen i →₀ B) : (F.cochain A).H i →+ C := by
  classical
  exact if hc : F.IsCycle c then
    (F.cochain A).desc (fun x => F.pair p x c)
      (by intro x y _ _; simp)
      (fun _ hx => F.pair_bdry_zero p hx hc)
  else 0

@[simp] lemma cycleEval_cl {c : F.gen i →₀ B} (hc : F.IsCycle c)
    {x : (F.cochain A).E i} (hx : (F.cochain A).Cycle x) :
    F.cycleEval p c ((F.cochain A).cl x) = F.pair p x c := by
  simp [cycleEval, hc, hx]

@[simp] lemma cycleEval_add {c d : F.gen i →₀ B} (hc : F.IsCycle c) (hd : F.IsCycle d) :
    F.cycleEval p (c + d) = F.cycleEval p c + F.cycleEval p d := by
  apply Cx.H_ext
  intro x hx
  simp [hc, hd, hx]

@[simp] lemma cycleEval_boundary (h : i + 1 = j) (c : F.gen j →₀ B) :
    F.cycleEval p (F.boundary h c) = 0 := by
  apply Cx.H_ext
  intro x hx
  rw [cycleEval_cl _ _ (isCycle_boundary ..) hx, pair_boundary_zero _ _ _ hx]
  rfl

lemma cycleEval_push {F G : Frame} (f : F ⟶ G)
    {c : F.gen i →₀ B} (hc : F.IsCycle c) (a : (G.cochain A).H i) :
    G.cycleEval p (f.push c) a = F.cycleEval p c ((f.pull A).H i a) := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj a
  simp [hx, hc, pair_push]

/-- Evaluation of cohomology against homology. -/
def pairH (h : i + j = 0) : (F.cochain A).H i →+ (F.chain B).H j →+ C :=
  AddMonoidHom.flip <|
    (F.chain B).desc (fun c => F.cycleEval p (F.chainEq i h c))
      (by intro c d hc hd; simp [hc, hd])
      (by rintro _ ⟨c, rfl⟩; rw [chainEq_d _ (j := i + 1) rfl, cycleEval_boundary])

lemma pairH_cl_right (h : i + j = 0) (a : (F.cochain A).H i)
    {c : (F.chain B).E j} (hc : (F.chain B).Cycle c) :
    F.pairH p h a ((F.chain B).cl c) = F.cycleEval p (F.chainEq i h c) a := by
  simp [pairH, hc]

@[simp] lemma pairH_cycleClass (h : i + j = 0) (a : (F.cochain A).H i)
    {c : F.gen i →₀ B} (hc : F.IsCycle c) :
    F.pairH p h a (F.cycleClass h c) = F.cycleEval p c a := by
  simp [cycleClass, pairH_cl_right, hc]

@[simp] lemma pairH_cl (h : i + j = 0)
    {x : (F.cochain A).E i} (hx : (F.cochain A).Cycle x)
    {c : (F.chain B).E j} (hc : (F.chain B).Cycle c) :
    F.pairH p h ((F.cochain A).cl x) ((F.chain B).cl c) = F.pair p x (F.chainEq i h c) := by
  simp [pairH_cl_right, hx, hc]

lemma pairH_map {F G : Frame} (f : F ⟶ G) (h : i + j = 0)
    (a : (G.cochain A).H i) (b : (F.chain B).H j) :
    G.pairH p h a ((f.chainMap B).H j b) = F.pairH p h ((f.pull A).H i a) b := by
  obtain ⟨c, hc, rfl⟩ := F.cycleClass_surj h b
  simp [hc, cycleEval_push]

/-! ## Compatibility with coefficient maps -/

variable {A' B' C' : Type} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  (q : A' →+ B' →+ C') (f : A →+ A') (g : B →+ B') (t : C →+ C')
  (comm : ∀ a b, t (p a b) = q (f a) (g b))
include comm

lemma map_pair (x : (F.cochain A).E i) (c : F.gen i →₀ B) :
    t (F.pair p x c) = F.pair q ((F.post f).f i x) (F.coeff g c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h, k]
  | single => simp [comm]

lemma map_cycleEval {c : F.gen i →₀ B} (hc : F.IsCycle c) (a : (F.cochain A).H i) :
    t (F.cycleEval p c a) = F.cycleEval q (F.coeff g c) ((F.post f).H i a) := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj a
  simp [hx, hc, map_pair F p q f g t comm]

lemma map_pairH (h : i + j = 0) (a : (F.cochain A).H i) (b : (F.chain B).H j) :
    t (F.pairH p h a b) = F.pairH q h ((F.post f).H i a) ((F.chainPost g).H j b) := by
  obtain ⟨c, hc, rfl⟩ := F.cycleClass_surj h b
  simp [hc, map_cycleEval F p q f g t comm]

end Frame
end OAI.NumberTheory.Transcendence.Betti
