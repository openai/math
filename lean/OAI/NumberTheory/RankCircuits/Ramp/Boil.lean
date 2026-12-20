module
-- OAI.NumberTheory.EllipticRank: sparse legality.

public import OAI.NumberTheory.RankCircuits.Ramp.Start
public import OAI.NumberTheory.RankCircuits.Ramp.Reorder

/-!
Boiling costs and scalar/vector decomposition helpers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

variable {P A B D : Obj.{0}}
open HChannel

@[internal] def boil [HFinite A] [Nonempty A] (c : P → A → ℝˢ) : HChannel P :=
  hot (opack fun p => opack (c p))

theorem boil_out [HFinite A] [Nonempty A] (c : P → A → ℝˢ) :
    out (boil c) = A := by
  unfold boil; generalize opack _ = x
  standardize; rfl

theorem boil_pull [Testable P] [Testable A] {R : Obj.{0}} [HFinite A] [Nonempty A]
    (c : P → A → ℝˢ) (l : Legal c) (x : R ⟶ᵢ P) :
    pull (boil c) x = boil (fun p => c (x p)) := by
  obtain ⟨f,rfl⟩ := getArray l
  standardize; rfl

theorem boil_prod [Testable P] [Testable A] [Testable B]
    [fa : HFinite A] [na : Nonempty A] [fb : HFinite B] [nb : Nonempty B]
    (c : P → A → ℝˢ) (d : P → B → ℝˢ) (lc : Legal c) (ld : Legal d) :
    prod (boil c) (boil d) =
      boil (fun p (z : A ×ᵢ B) => c p (ifst z) + d p (isnd z)) := by
  obtain ⟨f,rfl⟩ := getArray lc
  obtain ⟨g,rfl⟩ := getArray ld
  standardize with fa na fb nb
  unfold heat Channel.prod
  simp [prod_gibbs]

theorem boil_equiv [Testable P] [Testable A] [Testable B] {g : Scale}
    [fa : HFinite A] [na : Nonempty A] [fb : HFinite B] [nb : Nonempty B]
    (c : P → A → ℝˢ) (d : P → B → ℝˢ) (lc : Legal c) (ld : Legal d)
    (e : HEquiv A B) (h : ∀ p a, c p a = d p (e a)) :
    Relates g (boil c) (boil d) := by
  refine ⟨0, by trop, ?_⟩
  obtain ⟨x,rfl⟩ := getArray lc
  obtain ⟨y,rfl⟩ := getArray ld
  standardize with fa na fb nb h
  refine ⟨e, fun p => ?_⟩
  change ((gibbs (x p)).map e).tv (gibbs (y p)) ≤ 0
  rw [map_gibbs, show (fun b => x p (e.symm b)) = y p by funext b; simp [h], Prob.tv_self]

@[internal] def rperm {E : EC.Env} (o : ReadPerm E) : Packet E ⟶ᵢ Packet E :=
  opack fun p => o p

theorem pull_precomp {C : Obj.{0}} (K : HChannel B) (f : A ⟶ᵢ B) (x : C ⟶ᵢ A)
    (y : C ⟶ᵢ B) (h : ∀ p, f (x p) = y p) :
    pull (pull K f) x = pull K y := by
  standardize with h
  rw [← funext h]; rfl

local notation:70 X:71 " ⊗ₖ " Y:70 => HChannel.prod X Y
theorem Relates.precomp {g : Scale} {J : HChannel A} {K : HChannel B} {f : A ⟶ᵢ B}
    (r : Relates g J (HChannel.pull K f))
    (x : P ⟶ᵢ A) (y : P ⟶ᵢ B) (h : ∀ p, f (x p) = y p) :
    Relates g (HChannel.pull J x) (HChannel.pull K y) := by
  rw [← pull_precomp K f x y h]
  exact r.pull x

theorem Relates.attach {g : Scale} {K L K' L' : HChannel P}
    (r : Relates g (HChannel.prod K L) (HChannel.prod K' L'))
    (D : HChannel P) :
    Relates g (K ⊗ₖ L ⊗ₖ D) (K' ⊗ₖ L' ⊗ₖ D) :=
  (assoc ..).symm.trans ((r.prod (.refl _)).trans (assoc ..))

theorem Relates.insertBefore {g : Scale} {K L K' L' : HChannel P}
    (r : Relates g (HChannel.prod K L) (HChannel.prod K' L'))
    (D : HChannel P) :
    Relates g (K ⊗ₖ D ⊗ₖ L) (K' ⊗ₖ D ⊗ₖ L') :=
  ((Relates.refl _).prod (swap ..)).trans
    ((r.attach D).trans ((Relates.refl _).prod (swap ..)))

end OAI.NumberTheory.RankCircuits.Ramp
