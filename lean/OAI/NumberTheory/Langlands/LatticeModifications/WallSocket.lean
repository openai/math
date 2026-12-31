module

public import OAI.NumberTheory.Langlands.AG.GD.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import OAI.NumberTheory.Langlands.AG.Power

/-!
# Equivariant framed lattice data

For geometric realizations of prices we use integral equivariant gauge
systems ("sockets") connected by Laurent gauge families ("passes"). Everything
only uses perfect test points; later we work over perfected spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt

namespace Gauge

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}
  {A B : Type} [CommRing A] [CommRing B] [ZeroCast A p] [ZeroCast B p]
  [PerfectRing A p] [PerfectRing B p] (σ : Equiv.Perm E) (D : ℕ)

/-- Apply inverse Frobenius `D` times and undo `σ`. -/
def back : Gauge n E (Laurent p A) →* Gauge n E (Laurent p A) :=
  shiftMap σ.symm (Laurent.map (pfrobPow A p (-(D:ℤ))))

lemma back_apply (x : Gauge n E (Laurent p A)) (e : E) :
    back σ D x e = map (Laurent.map (pfrobPow A p (-(D:ℤ)))) x (σ e) := rfl

lemma Bounded.back {x : Gauge n E (Laurent p A)} {d} (h : x.Bounded d) :
    (back σ D x).Bounded d := by
  have h := h.map (pfrobPow A p (-(D:ℤ)))
  rw [Bounded, ← map_inv] at h ⊢
  exact ⟨fun e => h.1 (σ e), fun e => h.2 (σ e)⟩

lemma map_back (φ : A →+* B) (x : Gauge n E (Laurent p A)) :
    map (Laurent.map φ) (back σ D x) = back σ D (map (Laurent.map φ) x) := by
  have h : (Laurent.map (p := p) φ).comp (Laurent.map (pfrobPow A p (-(D:ℤ)))) =
      (Laurent.map (pfrobPow B p (-(D:ℤ)))).comp (Laurent.map φ) := by
    rw [← Laurent.map_comp, ← Laurent.map_comp]
    exact congrArg _ (RingHom.ext (map_pfrobPow p _ φ))
  exact congrArg (fun z => shiftMap σ.symm z x) h

lemma back_zero (x : Gauge n E (Laurent p A)) : back 1 0 x = x := by
  funext e
  rw [back_apply, Nat.cast_zero, neg_zero, pfrobPow_zero, Laurent.map_id]
  rfl

lemma back_back (τ : Equiv.Perm E) (m : ℕ) (x : Gauge n E (Laurent p A)) :
    back σ D (back τ m x) = back (τ*σ) (D+m) x := by
  unfold back
  simp only [Nat.cast_add, neg_add, pfrobPow_add, Laurent.map_comp]
  rfl

end Gauge

namespace Cable

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X}
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {D : ℕ}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

/-- Integral local system in chosen coordinates. -/
structure Socket (p : ℕ) [Fact p.Prime] [ZeroCast k p] (G : GD X) (n : ℕ) (E : Type) where
  wire {A : CommAlgCat.{0} k} [PerfectRing A p] (g : G.arr A) : Gauge n E (Laurent p A)
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (g : G.arr A) :
    Gauge.map (Laurent.map φ.hom.toRingHom) (wire g) = wire (G.arr.map φ g)
  comp {A : CommAlgCat.{0} k} [PerfectRing A p] (g h : G.arr A) (e) :
    wire (G.comp g h e) = wire h * wire g
  integral {A : CommAlgCat.{0} k} [PerfectRing A p] (g : G.arr A) : (wire g).Bounded 0


variable {a b c : Socket p G n E}

lemma Socket.ext (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (g : G.arr A),
    a.wire g = b.wire g) : a = b := by
  cases a; cases b
  congr; exact funext fun _ => funext fun _ => funext h

def Socket.pull (a : Socket p G n E) (u : GD.Map H G f) : Socket p H n E where
  wire g := a.wire (u.arr.app g)
  map _ _ := by rw [a.map, ← Space.Hom.naturality]
  comp _ _ _ := by rw [u.comp, a.comp]
  integral _ := a.integral _

def Socket.back (a : Socket p G n E) (σ : Equiv.Perm E) (D : ℕ) : Socket p G n E where
  wire g := Gauge.back σ D (a.wire g)
  map _ _ := by rw [Gauge.map_back, a.map]
  comp _ _ _ := by rw [a.comp, map_mul]
  integral _ := (a.integral _).back σ D

/-- Transition matrix, taking coordinates relative to `b` to coordinates relative to `a`. -/
structure Pass (a b : Socket p G n E) where
  T {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : Gauge n E (Laurent p A)
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : X A) :
    Gauge.map (Laurent.map φ.hom.toRingHom) (T x) = T (X.map φ x)
  act {A : CommAlgCat.{0} k} [PerfectRing A p] (g : G.arr A) :
    a.wire g * T (G.src.app g) = T (G.tgt.app g) * b.wire g

namespace Pass

variable {i j : ℕ}

lemma ext {v w : Pass a b} (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A),
    v.T x = w.T x) : v = w := by
  cases v; cases w
  congr; exact funext fun _ => funext fun _ => funext h

def pull (v : Pass a b) (u : GD.Map H G f) : Pass (a.pull u) (b.pull u) where
  T x := v.T (f.app x)
  map _ _ := by rw [v.map, ← Space.Hom.naturality]
  act g := by simpa only [u.src, u.tgt] using! v.act (u.arr.app g)

/-- Equality cast preserving the formula for `T`. -/
def cast {a' b'} (v : Pass a b) (h₁ : a = a') (h₂ : b = b') : Pass a' b' where
  T := v.T
  map := v.map
  act _ := by subst a' b'; exact v.act _

def refl (a : Socket p G n E) : Pass a a where
  T _ := 1
  map _ _ := map_one _
  act _ := by rw [mul_one, one_mul]

def symm (v : Pass a b) : Pass b a where
  T x := (v.T x)⁻¹
  map _ _ := by rw [map_inv, v.map]
  act _ := by rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← v.act, mul_inv_cancel_right]

def comp (v : Pass a b) (w : Pass b c) : Pass a c where
  T x := v.T x * w.T x
  map _ _ := by rw [map_mul, v.map, w.map]
  act _ := by rw [← mul_assoc, v.act, mul_assoc, w.act, mul_assoc]

def back (v : Pass a b) (σ : Equiv.Perm E) (D : ℕ) : Pass (a.back σ D) (b.back σ D) where
  T x := Gauge.back σ D (v.T x)
  map _ _ := by rw [Gauge.map_back, v.map]
  act g := by simpa only [map_mul] using! congrArg (Gauge.back σ D) (v.act g)

def Narrow (v : Pass a b) (i : ℕ) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A), (v.T x).Bounded i

lemma narrow_refl : (refl a).Narrow 0 := by
  intro A inst x
  rw [Nat.cast_zero]
  exact Gauge.one_bounded

namespace Narrow

variable {v : Pass a b}

lemma mono (h : v.Narrow i) (e : i ≤ j) : v.Narrow j :=
  fun _ _ x => (h x).weaken (Int.ofNat_le.mpr e)

lemma pull (h : v.Narrow i) (u : GD.Map H G f) : (v.pull u).Narrow i := fun _ _ _ => h _

lemma symm (h : v.Narrow i) : v.symm.Narrow i := fun _ _ x => (h x).inv

lemma comp (h : v.Narrow i) {w : Pass b c} (g : w.Narrow j) :
    (v.comp w).Narrow (i+j) := by
  intro A inst x
  rw [Nat.cast_add]
  exact (h x).mul (g x)

lemma back (h : v.Narrow i) (σ : Equiv.Perm E) (D : ℕ) :
    (v.back σ D).Narrow i := fun _ _ x => (h x).back σ D

end Narrow
end Pass
end Cable
end OAI.NumberTheory.Langlands.LatticeModifications
