module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# A small API for finite word polynomials

Free associative algebra (i.e. tensor algebra of a free module, or
monoid algebra of a free monoid). Here the multiplication is
concatenation, NOT shuffle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Finset

/-- Free associative algebra. -/
def T (k α : Type*) [CommRing k] := MonoidAlgebra k (FreeMonoid α)
  deriving Ring, Algebra k

namespace T

variable {k α : Type*} [CommRing k]


def equiv : T k α ≃ₗ[k] (List α →₀ k) :=
  MonoidAlgebra.coeffLinearEquiv (M := FreeMonoid α) _

def coeff (w : List α) : T k α →ₗ[k] k :=
  (Finsupp.lapply w).comp equiv.toLinearMap

def get (P : T k α) (w : List α) := coeff w P

instance : CoeFun (T k α) (fun _ => List α → k) := ⟨get⟩

@[simp] lemma coeff_apply (w) (P : T k α) : coeff w P = P w := rfl

variable (P Q : T k α)

@[simp] lemma coeff_zero (w) : (0 : T k α) w = 0 := rfl

@[simp] lemma coeff_add (w) : (P+Q) w = P w + Q w := rfl

@[simp] lemma coeff_sub (w) : (P-Q) w = P w - Q w := rfl

@[simp] lemma coeff_neg (w) : (-P) w = -(P w) := rfl

@[simp] lemma coeff_smul (r : k) (w) : (r • P) w = r * P w := rfl

@[simp] lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → T k α) (w) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w :=
  map_sum (coeff w) _ _

variable {P Q}

@[ext] lemma ext (h : ∀ w, P w = Q w) : P = Q :=
  equiv.injective (Finsupp.ext h)

def support (P : T k α) := (equiv P).support

@[simp] lemma mem_support {w} : w ∈ P.support ↔ P w ≠ 0 := Finsupp.mem_support_iff

variable (k)

def W (w : List α) : T k α :=
  MonoidAlgebra.single (FreeMonoid.ofList w) 1

def X (a : α) : T k α := W k [a]

@[simp] lemma coeff_W [DecidableEq α] (w v : List α) :
    W k w v = if w = v then 1 else 0 :=
  show Finsupp.single w (1 : k) v = _ from Finsupp.single_apply

@[simp] lemma coeff_X [DecidableEq α] (a : α) (v) :
    X k a v = if [a] = v then 1 else 0 :=
  coeff_W k [a] v

lemma W_nil : W k ([] : List α) = 1 := rfl

@[simp] lemma coeff_one (v) :
    (1 : T k α) v = if v = [] then 1 else 0 := by
  classical
  cases v <;> simp [← W_nil]

lemma W_append (u v : List α) : W k (u ++ v) = W k u * W k v := by
  have h := (MonoidAlgebra.single_mul_single
    (FreeMonoid.ofList u) (FreeMonoid.ofList v) (1 : k) 1).symm
  rw [mul_one] at h
  exact h

lemma W_cons (a : α) (w) : W k (a :: w) = X k a * W k w :=
  W_append k [a] w

lemma W_replicate (n : ℕ) (a : α) : W k (List.replicate n a) = X k a ^ n := by
  induction n <;> simp [W_nil, List.replicate_succ, W_cons, pow_succ', *]

variable {k}

lemma expansion (P : T k α) : ∑ w ∈ P.support, P w • W k w = P := by
  classical
  ext w
  simp; exact Eq.symm

/-! ## Support and induction -/

def On (p : List α → Prop) (P : T k α) := ∀ w, P w ≠ 0 → p w

variable {p q : List α → Prop}

namespace On

lemma zero : On p (0 : T k α) := by simp [On]

lemma off (h : On p P) {w} (hw : ¬p w) : P w = 0 := not_not.1 (fun H => hw (h w H))

lemma mono (h : On p P) (hq : ∀ w, p w → q w) : On q P :=
  fun w hw => hq w (h w hw)

lemma and (h : On p P) (g : On q P) : On (fun w => p w ∧ q w) P :=
  fun w hw => ⟨h w hw, g w hw⟩

lemma add (h : On p P) (g : On p Q) : On p (P + Q) := by
  intro w hw; by_contra hn; exact hw (by simp [h.off hn, g.off hn])

lemma smul (h : On p P) (c : k) : On p (c • P) := by
  intro w hw; by_contra hn; exact hw (by simp [h.off hn])

lemma neg (h : On p P) : On p (-P) := by simpa using h.smul (-1)

lemma sub (h : On p P) (g : On p Q) : On p (P-Q) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma word {w} (h : p w) : On p (W k w) := by
  classical
  intro v hv; by_cases e : w = v
  · exact e ▸ h
  · exact (hv (by simp [e])).elim

lemma letter {a} (h : p [a]) : On p (X k a) := word h

lemma one (h : p []) : On p (1 : T k α) := word h

lemma mem (U : Submodule k (T k α)) (hp : On p P) (h : ∀ w, p w → W k w ∈ U) :
    P ∈ U := by
  rw [← expansion P]
  exact sum_mem (fun w hw => U.smul_mem _ (h _ (hp w (mem_support.1 hw))))

end On

def space (k : Type*) [CommRing k] (p : List α → Prop) : Submodule k (T k α) where
  carrier := {P | On p P}
  zero_mem' := On.zero
  add_mem' := On.add
  smul_mem' c _ h := On.smul h c

@[elab_as_elim] lemma On.simple {motive : T k α → Prop} (h : On p P)
    (word : ∀ w, p w → motive (W k w))
    (zero : motive 0)
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (smul : ∀ c : k, ∀ P, motive P → motive (c • P)) : motive P :=
  h.mem { carrier := {P | motive P}
          zero_mem' := zero
          add_mem' := add _ _
          smul_mem' := smul } word

@[elab_as_elim] lemma induct {motive : T k α → Prop} (P : T k α)
    (word : ∀ w, motive (W k w))
    (zero : motive 0)
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (smul : ∀ c : k, ∀ P, motive P → motive (c • P)) : motive P :=
  On.simple (P := P) (p := fun _ => True) (fun _ _ => trivial) (fun w _ => word w) zero add smul

@[elab_as_elim] lemma On.induct {motive : ∀ P : T k α, On p P → Prop} (h : On p P)
    (word : ∀ w, (hw : p w) → motive (W k w) (On.word hw))
    (zero : motive 0 On.zero)
    (add : ∀ P Q h g, motive P h → motive Q g → motive (P+Q) (h.add g))
    (smul : ∀ c : k, ∀ P h, motive P h → motive (c • P) (h.smul c)) : motive P h := by
  obtain ⟨_, H⟩ : ∃ h, motive P h := by
    refine h.simple (fun w hw => ⟨_, word w hw⟩) ⟨_, zero⟩ ?_ ?_
    · rintro _ _ ⟨_, H⟩ ⟨_, G⟩; exact ⟨_, add _ _ _ _ H G⟩
    · rintro _ _ ⟨_, H⟩; exact ⟨_, smul _ _ _ H⟩
  exact H

lemma On.mul {r : List α → Prop} (hp : On p P) (hq : On q Q)
    (h : ∀ u v, p u → q v → r (u ++ v)) : On r (P * Q) := by
  refine hp.mem ((space k r).comap (LinearMap.mulRight k Q)) (fun u hu =>
    hq.mem ((space k r).comap (LinearMap.mulLeft k (W k u))) (fun v hv => ?_))
  change On r (W k u * W k v)
  rw [← W_append]; exact On.word (h u v hu hv)

lemma On.eq_zero (hp : On p P) (h : ∀ w, p w → P w = 0) : P = 0 := by
  ext w; by_cases hw : p w
  · exact h _ hw
  · exact hp.off hw

lemma has_coeff (hP : P ≠ 0) : ∃ w, P w ≠ 0 := by
  by_contra! h
  exact hP (ext h)

lemma support_nonempty (hP : P ≠ 0) : P.support.Nonempty := by
  obtain ⟨w, hw⟩ := has_coeff hP; exact ⟨w, mem_support.2 hw⟩

lemma bounded (f : List α → ℕ) (P : T k α) : ∃ n, On (fun w => f w ≤ n) P :=
  ⟨P.support.sup f, fun _ hw => le_sup (mem_support.2 hw)⟩

lemma has_max (f : List α → ℕ) (hP : P ≠ 0) :
    ∃ w, P w ≠ 0 ∧ On (fun v => f v ≤ f w) P := by
  simpa [On] using P.support.exists_max_image f (support_nonempty hP)

/-! ## Linear and algebra lifts -/

variable {M : Type*} [AddCommMonoid M] [Module k M]

def lift (f : List α → M) : T k α →ₗ[k] M :=
  (Finsupp.lift M k _ f).comp equiv.toLinearMap

@[simp] lemma lift_W (f : List α → M) (w) :
    lift f (W k w) = f w :=
  congrFun ((Finsupp.lift M k _).symm_apply_apply f) w

lemma On.agree (hp : On p P) (f g : T k α →ₗ[k] M)
    (h : ∀ w, p w → f (W k w) = g (W k w)) : f P = g P :=
  by induction hp using On.induct <;> simp [*]

lemma linear_ext {f g : T k α →ₗ[k] M} (h : ∀ w, f (W k w) = g (W k w)) : f = g :=
  LinearMap.ext (fun _ => On.agree (p := fun _ => True) (fun _ _ => trivial) f g (fun _ _ => h _))

variable {R : Type*} [Semiring R] [Algebra k R]

def subLetters (f : α → R) : T k α →ₐ[k] R :=
  MonoidAlgebra.lift k R (FreeMonoid α) (FreeMonoid.lift f)

lemma subLetters_W (f : α → R) (w) :
    subLetters f (W k w) = (w.map f).prod := by
  rw [← FreeMonoid.lift_ofList]
  exact MonoidAlgebra.lift_of (R := k) (FreeMonoid.lift f) (FreeMonoid.ofList w)

@[simp] lemma subLetters_X (f : α → R) (a) :
    subLetters f (X k a) = f a := by
  simp [X, subLetters_W]

lemma alg_ext {f g : T k α →ₐ[k] R} (h : ∀ a, f (X k a) = g (X k a)) : f = g := by
  refine AlgHom.toLinearMap_injective (linear_ext (fun w => ?_))
  change f _ = g _
  induction w <;> simp [W_nil, W_cons, *]

@[elab_as_elim] lemma induct_left {motive : T k α → Prop} (P : T k α)
    (one : motive 1)
    (letter : ∀ a P, motive P → motive (X k a * P))
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (smul : ∀ c : k, ∀ P, motive P → motive (c • P)) : motive P := by
  refine induct P ?_ (by simpa using smul 0 1 one) add smul
  intro w
  induction w with
  | nil => exact one
  | cons a w ih => rw [W_cons]; exact letter _ _ ih

@[simp] lemma coeff_X_nil (a : α) (P : T k α) : (X k a * P) [] = 0 := by
  classical
  induction P using induct with
  | word => rw [← W_cons]; simp
  | _ => simp [mul_add, *]

@[simp] lemma coeff_X_cons [DecidableEq α] (a : α) (P : T k α) (b w) :
    (X k a * P) (b :: w) = if a = b then P w else 0 := by
  induction P using induct with
  | word => rw [← W_cons]; by_cases h : a = b <;> simp [h]
  | _ => by_cases h : a = b <;> subst_vars <;> simp [mul_add, *]

section map
variable {l : Type*} [CommRing l] (f : k →+* l)

def base : T k α →+* T l α :=
  MonoidAlgebra.mapRingHom (FreeMonoid α) f

@[simp] lemma coeff_base (P : T k α) (w) : base f P w = f (P w) :=
  MonoidAlgebra.coeff_mapRingHom (M := FreeMonoid α) f P (FreeMonoid.ofList w)

@[simp] lemma base_W (w : List α) : base f (W k w) = W l w := by
  classical
  ext; simp [apply_ite f]

@[simp] lemma base_X (a : α) : base f (X k a) = X l a :=
  base_W _ _

lemma base_smul (P : T k α) (c : k) :
    base f (c • P) = f c • base f P := by ext; simp

lemma On.base_map (h : On p P) : On p (base f P) := by
  intro w hw
  exact h w (fun e => hw (by simp [e]))

end map

/-! ## Projection -/

def part (p : List α → Prop) : T k α →ₗ[k] T k α := by
  classical
  exact lift fun w => if p w then W k w else 0

lemma part_W (p : List α → Prop) (w) [Decidable (p w)] :
    part p (W k w) = if p w then W k w else 0 := by
  by_cases h : p w <;> simp [part, h]

@[simp] lemma coeff_part (p : List α → Prop) (P : T k α) (w) [Decidable (p w)] :
    part p P w = if p w then P w else 0 := by
  classical
  induction P using induct with
  | word v =>
    by_cases h : v = w
    · subst v
      by_cases h : p w <;> simp [part_W, h]
    · rw [part_W]; split <;> simp [h]
  | _ => by_cases h : p w <;> simp [*]

lemma on_part (p : List α → Prop) (P : T k α) : On p (part p P) := by
  classical
  intro w hw
  by_contra hn; exact hw (by simp [hn])

lemma On.part_on (h : On p P) (q) : On p (part q P) := by
  classical
  intro w hw
  exact h w (fun e => hw (by simp [e]))

lemma On.part_eq (h : On p P) : part p P = P := by
  classical
  ext w
  by_cases hw : p w
  · simp [hw]
  · simp [h.off hw]

lemma On.part_zero (h : On p P) (hq : ∀ w, p w → ¬q w) : part q P = 0 := by
  classical
  exact (h.part_on q).eq_zero (fun w hw => by simp [hq w hw])

lemma on_sub_part (p : List α → Prop) (P : T k α) :
    On (fun w => ¬p w) (P - part p P) := by
  classical
  intro w hw hp; exact hw (by simp [hp])

/-- Homogeneous for word length. -/
abbrev Homog (n : ℕ) (P : T k α) := On (fun w => w.length = n) P

lemma Homog.mul {m n} (h : Homog m P) (g : Homog n Q) : Homog (m+n) (P*Q) :=
  On.mul h g (fun _ _ hr hs => by simp [hr, hs])

lemma coeff_homog_mul (u v : List α) (h : Homog u.length P) :
    (P * Q) (u ++ v) = P u * Q v := by
  classical
  induction h using On.induct with
  | word r hr =>
    induction Q using induct with
    | word s =>
      rw [← W_append]
      by_cases e : r = u
      · simp [e]
      · have ne : r ++ s ≠ u ++ v := fun hn => e (List.append_inj hn hr).1
        simp [e, ne]
    | _ => simp [*, mul_add, mul_left_comm]
  | _ => simp [*, add_mul, mul_assoc]

end T

end OAI.NumberTheory.Transcendence.MixedTate.EDS
